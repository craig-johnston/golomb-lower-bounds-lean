import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step72635 : Forces 13 101 10 [1,3,0,0,8,0,0,6,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step132040 : Forces 13 101 11 [1,3,9,0,8,0,0,6,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step132041 : Forces 13 101 11 [1,3,9,10,8,0,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a089a318a),(3334,p 0x25291e318c)] ?_
  decide +kernel

theorem step208033 : Forces 13 101 12 [1,3,9,0,8,10,0,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step208034 : Forces 13 101 12 [1,3,9,11,8,10,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x65325282239cc),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step417123 : Forces 13 101 15 [1,3,9,0,8,10,11,6,0,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step417124 : Forces 13 101 15 [1,3,9,14,8,10,11,6,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step437772 : Forces 13 101 16 [1,3,9,0,8,10,11,6,14,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437773 : Forces 13 101 16 [1,3,9,15,8,10,11,6,14,0,5,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step437774 : Forces 13 101 16 [1,3,9,0,8,10,11,6,14,15,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step417125 : Forces 13 101 15 [1,3,9,0,8,10,11,6,14,0,5,2] [] Required := by
  refine splitGap ?_ step437772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437773⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417126 : Forces 13 101 15 [1,3,9,0,8,10,11,6,0,14,5,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step375449 : Forces 13 101 14 [1,3,9,0,8,10,11,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step417123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417124⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417125⟩, step417126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300149 : Forces 13 101 13 [1,3,9,0,8,10,11,6,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step375449
  decide +kernel

theorem step208035 : Forces 13 101 12 [1,3,9,0,8,10,11,6,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step300149
  decide +kernel

theorem step417127 : Forces 13 101 15 [1,3,9,0,8,10,0,6,11,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step437775 : Forces 13 101 16 [1,3,9,14,8,10,0,6,11,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step437776 : Forces 13 101 16 [1,3,9,14,8,10,15,6,11,0,5,2] [] Required := by
  refine collision 3 6 6 9 32 ?_
  decide +kernel

theorem step437777 : Forces 13 101 16 [1,3,9,14,8,10,0,6,11,15,5,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step417128 : Forces 13 101 15 [1,3,9,14,8,10,0,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step437775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437776⟩, True.intro⟩, True.intro⟩, step437777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437778 : Forces 13 101 16 [1,3,9,0,8,10,14,6,11,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437779 : Forces 13 101 16 [1,3,9,15,8,10,14,6,11,0,5,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step437780 : Forces 13 101 16 [1,3,9,0,8,10,14,6,11,15,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step417129 : Forces 13 101 15 [1,3,9,0,8,10,14,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step437778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437779⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437781 : Forces 13 101 16 [1,3,9,0,8,10,0,6,11,14,5,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step437782 : Forces 13 101 16 [1,3,9,15,8,10,0,6,11,14,5,2] [] Required := by
  refine collision 2 5 8 12 32 ?_
  decide +kernel

theorem step437783 : Forces 13 101 16 [1,3,9,0,8,10,15,6,11,14,5,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step417130 : Forces 13 101 15 [1,3,9,0,8,10,0,6,11,14,5,2] [] Required := by
  refine splitGap ?_ step437781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437782⟩, True.intro⟩, True.intro⟩, step437783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375450 : Forces 13 101 14 [1,3,9,0,8,10,0,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step417127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417128⟩, True.intro⟩, True.intro⟩, step417129⟩, True.intro⟩, True.intro⟩, step417130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300150 : Forces 13 101 13 [1,3,9,0,8,10,0,6,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step375450
  decide +kernel

theorem step208036 : Forces 13 101 12 [1,3,9,0,8,10,0,6,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step300150
  decide +kernel

theorem step208037 : Forces 13 101 12 [1,3,9,0,8,10,0,6,0,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step132042 : Forces 13 101 11 [1,3,9,0,8,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step208033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step208034⟩, True.intro⟩, True.intro⟩, step208035⟩, True.intro⟩, step208036⟩, step208037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132043 : Forces 13 101 11 [1,3,9,0,8,0,10,6,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step132044 : Forces 13 101 11 [1,3,9,0,8,0,0,6,10,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x52943c63182108)] ?_
  decide +kernel

theorem step132045 : Forces 13 101 11 [1,3,9,0,8,0,0,6,0,10,5,2] [] Required := by
  refine priced 1 [(1,p 0x4a523c63182108)] ?_
  decide +kernel

theorem step72636 : Forces 13 101 10 [1,3,9,0,8,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step132040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132041⟩, True.intro⟩, step132042⟩, step132043⟩, True.intro⟩, step132044⟩, step132045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132046 : Forces 13 101 11 [1,3,0,9,8,0,0,6,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step208038 : Forces 13 101 12 [1,3,10,9,8,0,0,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step208039 : Forces 13 101 12 [1,3,10,9,8,11,0,6,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step208040 : Forces 13 101 12 [1,3,10,9,8,0,11,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step208041 : Forces 13 101 12 [1,3,10,9,8,0,0,6,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step208042 : Forces 13 101 12 [1,3,10,9,8,0,0,6,0,11,5,2] [] Required := by
  refine priced 5 [(1,p 0x54a4a089e318a),(1,p 0x25291e318c),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step132047 : Forces 13 101 11 [1,3,10,9,8,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step208038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208039⟩, step208040⟩, True.intro⟩, step208041⟩, step208042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208043 : Forces 13 101 12 [1,3,0,9,8,10,0,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step300151 : Forces 13 101 13 [1,3,11,9,8,10,0,6,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step300152 : Forces 13 101 13 [1,3,11,9,8,10,12,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step300153 : Forces 13 101 13 [1,3,11,9,8,10,0,6,12,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step300154 : Forces 13 101 13 [1,3,11,9,8,10,0,6,0,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step208044 : Forces 13 101 12 [1,3,11,9,8,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step300151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300152⟩, True.intro⟩, step300153⟩, step300154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208045 : Forces 13 101 12 [1,3,0,9,8,10,11,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step208046 : Forces 13 101 12 [1,3,0,9,8,10,0,6,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step208047 : Forces 13 101 12 [1,3,0,9,8,10,0,6,0,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step132048 : Forces 13 101 11 [1,3,0,9,8,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step208043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208044⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208045⟩, True.intro⟩, step208046⟩, step208047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208048 : Forces 13 101 12 [1,3,0,9,8,0,10,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step300155 : Forces 13 101 13 [1,3,11,9,8,0,10,6,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step300156 : Forces 13 101 13 [1,3,11,9,8,12,10,6,0,0,5,2] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step300157 : Forces 13 101 13 [1,3,11,9,8,0,10,6,12,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step300158 : Forces 13 101 13 [1,3,11,9,8,0,10,6,0,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step208049 : Forces 13 101 12 [1,3,11,9,8,0,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step300155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300156⟩, True.intro⟩, True.intro⟩, step300157⟩, step300158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300159 : Forces 13 101 13 [1,3,0,9,8,11,10,6,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step300160 : Forces 13 101 13 [1,3,12,9,8,11,10,6,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step300161 : Forces 13 101 13 [1,3,0,9,8,11,10,6,12,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step300162 : Forces 13 101 13 [1,3,0,9,8,11,10,6,0,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step208050 : Forces 13 101 12 [1,3,0,9,8,11,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step300159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300160⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300161⟩, step300162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208051 : Forces 13 101 12 [1,3,0,9,8,0,10,6,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step208052 : Forces 13 101 12 [1,3,0,9,8,0,10,6,0,11,5,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step132049 : Forces 13 101 11 [1,3,0,9,8,0,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step208048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208049⟩, True.intro⟩, True.intro⟩, step208050⟩, True.intro⟩, True.intro⟩, step208051⟩, step208052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208053 : Forces 13 101 12 [1,3,0,9,8,0,0,6,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step300163 : Forces 13 101 13 [1,3,11,9,8,0,0,6,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step300164 : Forces 13 101 13 [1,3,11,9,8,12,0,6,10,0,5,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step300165 : Forces 13 101 13 [1,3,11,9,8,0,12,6,10,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step300166 : Forces 13 101 13 [1,3,11,9,8,0,0,6,10,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step208054 : Forces 13 101 12 [1,3,11,9,8,0,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step300163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300164⟩, step300165⟩, True.intro⟩, True.intro⟩, step300166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300167 : Forces 13 101 13 [1,3,0,9,8,11,0,6,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step300168 : Forces 13 101 13 [1,3,12,9,8,11,0,6,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step300169 : Forces 13 101 13 [1,3,0,9,8,11,12,6,10,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step300170 : Forces 13 101 13 [1,3,0,9,8,11,0,6,10,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step208055 : Forces 13 101 12 [1,3,0,9,8,11,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step300167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300168⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300169⟩, True.intro⟩, True.intro⟩, step300170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208056 : Forces 13 101 12 [1,3,0,9,8,0,11,6,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step208057 : Forces 13 101 12 [1,3,0,9,8,0,0,6,10,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step132050 : Forces 13 101 11 [1,3,0,9,8,0,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step208053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208054⟩, True.intro⟩, True.intro⟩, step208055⟩, step208056⟩, True.intro⟩, True.intro⟩, step208057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132051 : Forces 13 101 11 [1,3,0,9,8,0,0,6,0,10,5,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step72637 : Forces 13 101 10 [1,3,0,9,8,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step132046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132047⟩, True.intro⟩, True.intro⟩, step132048⟩, step132049⟩, True.intro⟩, step132050⟩, step132051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132052 : Forces 13 101 11 [1,3,0,0,8,9,0,6,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step208058 : Forces 13 101 12 [1,3,10,0,8,9,0,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step300171 : Forces 13 101 13 [1,3,10,11,8,9,0,6,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step300172 : Forces 13 101 13 [1,3,10,11,8,9,12,6,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step437784 : Forces 13 101 16 [1,3,10,11,8,9,0,6,12,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step437785 : Forces 13 101 16 [1,3,10,11,8,9,15,6,12,0,5,2] [] Required := by
  refine collision 0 5 6 9 33 ?_
  decide +kernel

theorem step437786 : Forces 13 101 16 [1,3,10,11,8,9,0,6,12,15,5,2] [] Required := by
  refine collision 1 5 8 11 32 ?_
  decide +kernel

theorem step417131 : Forces 13 101 15 [1,3,10,11,8,9,0,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step437784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437785⟩, True.intro⟩, True.intro⟩, step437786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375451 : Forces 13 101 14 [1,3,10,11,8,9,0,6,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step417131
  decide +kernel

theorem step300173 : Forces 13 101 13 [1,3,10,11,8,9,0,6,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step375451
  decide +kernel

theorem step300174 : Forces 13 101 13 [1,3,10,11,8,9,0,6,0,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step208059 : Forces 13 101 12 [1,3,10,11,8,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step300171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300172⟩, True.intro⟩, step300173⟩, step300174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208060 : Forces 13 101 12 [1,3,10,0,8,9,11,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step208061 : Forces 13 101 12 [1,3,10,0,8,9,0,6,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step208062 : Forces 13 101 12 [1,3,10,0,8,9,0,6,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step132053 : Forces 13 101 11 [1,3,10,0,8,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step208058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step208059⟩, True.intro⟩, True.intro⟩, step208060⟩, True.intro⟩, step208061⟩, step208062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208063 : Forces 13 101 12 [1,3,0,10,8,9,0,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step300175 : Forces 13 101 13 [1,3,11,10,8,9,0,6,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step300176 : Forces 13 101 13 [1,3,11,10,8,9,12,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step300177 : Forces 13 101 13 [1,3,11,10,8,9,0,6,12,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step300178 : Forces 13 101 13 [1,3,11,10,8,9,0,6,0,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step208064 : Forces 13 101 12 [1,3,11,10,8,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step300175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300176⟩, True.intro⟩, step300177⟩, step300178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208065 : Forces 13 101 12 [1,3,0,10,8,9,11,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step208066 : Forces 13 101 12 [1,3,0,10,8,9,0,6,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step208067 : Forces 13 101 12 [1,3,0,10,8,9,0,6,0,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step132054 : Forces 13 101 11 [1,3,0,10,8,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step208063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208064⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208065⟩, True.intro⟩, step208066⟩, step208067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208068 : Forces 13 101 12 [1,3,0,0,8,9,10,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step300179 : Forces 13 101 13 [1,3,11,0,8,9,10,6,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step300180 : Forces 13 101 13 [1,3,11,12,8,9,10,6,0,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step375452 : Forces 13 101 14 [1,3,11,0,8,9,10,6,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step375453 : Forces 13 101 14 [1,3,11,13,8,9,10,6,12,0,5,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step375454 : Forces 13 101 14 [1,3,11,0,8,9,10,6,12,13,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step300181 : Forces 13 101 13 [1,3,11,0,8,9,10,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step375452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step375453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300182 : Forces 13 101 13 [1,3,11,0,8,9,10,6,0,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step208069 : Forces 13 101 12 [1,3,11,0,8,9,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step300179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step300180⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300181⟩, step300182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208070 : Forces 13 101 12 [1,3,0,11,8,9,10,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step208071 : Forces 13 101 12 [1,3,0,0,8,9,10,6,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step208072 : Forces 13 101 12 [1,3,0,0,8,9,10,6,0,11,5,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step132055 : Forces 13 101 11 [1,3,0,0,8,9,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step208068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208069⟩, step208070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208071⟩, step208072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208073 : Forces 13 101 12 [1,3,0,0,8,9,0,6,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step300183 : Forces 13 101 13 [1,3,11,0,8,9,0,6,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step375455 : Forces 13 101 14 [1,3,11,12,8,9,0,6,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step375456 : Forces 13 101 14 [1,3,11,12,8,9,13,6,10,0,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step375457 : Forces 13 101 14 [1,3,11,12,8,9,0,6,10,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step300184 : Forces 13 101 13 [1,3,11,12,8,9,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step375455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375456⟩, True.intro⟩, True.intro⟩, step375457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375458 : Forces 13 101 14 [1,3,11,0,8,9,12,6,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step375459 : Forces 13 101 14 [1,3,11,13,8,9,12,6,10,0,5,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step375460 : Forces 13 101 14 [1,3,11,0,8,9,12,6,10,13,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step300185 : Forces 13 101 13 [1,3,11,0,8,9,12,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step375458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step375459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300186 : Forces 13 101 13 [1,3,11,0,8,9,0,6,10,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step208074 : Forces 13 101 12 [1,3,11,0,8,9,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step300183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step300184⟩, True.intro⟩, True.intro⟩, step300185⟩, True.intro⟩, True.intro⟩, step300186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300187 : Forces 13 101 13 [1,3,0,11,8,9,0,6,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step300188 : Forces 13 101 13 [1,3,12,11,8,9,0,6,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step300189 : Forces 13 101 13 [1,3,0,11,8,9,12,6,10,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step300190 : Forces 13 101 13 [1,3,0,11,8,9,0,6,10,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step208075 : Forces 13 101 12 [1,3,0,11,8,9,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step300187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300188⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300189⟩, True.intro⟩, True.intro⟩, step300190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208076 : Forces 13 101 12 [1,3,0,0,8,9,11,6,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step208077 : Forces 13 101 12 [1,3,0,0,8,9,0,6,10,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step132056 : Forces 13 101 11 [1,3,0,0,8,9,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step208073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208074⟩, step208075⟩, True.intro⟩, True.intro⟩, step208076⟩, True.intro⟩, True.intro⟩, step208077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132057 : Forces 13 101 11 [1,3,0,0,8,9,0,6,0,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step72638 : Forces 13 101 10 [1,3,0,0,8,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step132052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132053⟩, step132054⟩, True.intro⟩, True.intro⟩, step132055⟩, True.intro⟩, step132056⟩, step132057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132058 : Forces 13 101 11 [1,3,0,0,8,0,9,6,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step208078 : Forces 13 101 12 [1,3,10,0,8,0,9,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step300191 : Forces 13 101 13 [1,3,10,11,8,0,9,6,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step300192 : Forces 13 101 13 [1,3,10,11,8,12,9,6,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step446266 : Forces 13 101 17 [1,3,10,11,8,0,9,6,12,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step446267 : Forces 13 101 17 [1,3,10,11,8,16,9,6,12,0,5,2] [] Required := by
  refine collision 0 4 5 7 25 ?_
  decide +kernel

theorem step446268 : Forces 13 101 17 [1,3,10,11,8,0,9,6,12,16,5,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step437787 : Forces 13 101 16 [1,3,10,11,8,0,9,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step446266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446267⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417132 : Forces 13 101 15 [1,3,10,11,8,0,9,6,12,0,5,2] [] Required := by
  refine advance 6 8 ?_ step437787
  decide +kernel

theorem step375461 : Forces 13 101 14 [1,3,10,11,8,0,9,6,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step417132
  decide +kernel

theorem step300193 : Forces 13 101 13 [1,3,10,11,8,0,9,6,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step375461
  decide +kernel

theorem step300194 : Forces 13 101 13 [1,3,10,11,8,0,9,6,0,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step208079 : Forces 13 101 12 [1,3,10,11,8,0,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step300191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300192⟩, True.intro⟩, True.intro⟩, step300193⟩, step300194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300195 : Forces 13 101 13 [1,3,10,0,8,11,9,6,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step300196 : Forces 13 101 13 [1,3,10,12,8,11,9,6,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step446269 : Forces 13 101 17 [1,3,10,0,8,11,9,6,12,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446270 : Forces 13 101 17 [1,3,10,16,8,11,9,6,12,0,5,2] [] Required := by
  refine collision 0 5 5 9 38 ?_
  decide +kernel

theorem step446271 : Forces 13 101 17 [1,3,10,0,8,11,9,6,12,16,5,2] [] Required := by
  refine collision 4 7 8 10 28 ?_
  decide +kernel

theorem step437788 : Forces 13 101 16 [1,3,10,0,8,11,9,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step446269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417133 : Forces 13 101 15 [1,3,10,0,8,11,9,6,12,0,5,2] [] Required := by
  refine advance 6 8 ?_ step437788
  decide +kernel

theorem step375462 : Forces 13 101 14 [1,3,10,0,8,11,9,6,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step417133
  decide +kernel

theorem step300197 : Forces 13 101 13 [1,3,10,0,8,11,9,6,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step375462
  decide +kernel

theorem step300198 : Forces 13 101 13 [1,3,10,0,8,11,9,6,0,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step208080 : Forces 13 101 12 [1,3,10,0,8,11,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step300195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step300196⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300197⟩, step300198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208081 : Forces 13 101 12 [1,3,10,0,8,0,9,6,11,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step208082 : Forces 13 101 12 [1,3,10,0,8,0,9,6,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step132059 : Forces 13 101 11 [1,3,10,0,8,0,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step208078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step208079⟩, True.intro⟩, step208080⟩, True.intro⟩, True.intro⟩, step208081⟩, step208082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208083 : Forces 13 101 12 [1,3,0,10,8,0,9,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step208084 : Forces 13 101 12 [1,3,11,10,8,0,9,6,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step300199 : Forces 13 101 13 [1,3,0,10,8,11,9,6,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step300200 : Forces 13 101 13 [1,3,12,10,8,11,9,6,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step300201 : Forces 13 101 13 [1,3,0,10,8,11,9,6,12,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step300202 : Forces 13 101 13 [1,3,0,10,8,11,9,6,0,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step208085 : Forces 13 101 12 [1,3,0,10,8,11,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step300199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300200⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300201⟩, step300202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300203 : Forces 13 101 13 [1,3,0,10,8,0,9,6,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step300204 : Forces 13 101 13 [1,3,12,10,8,0,9,6,11,0,5,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step375463 : Forces 13 101 14 [1,3,0,10,8,12,9,6,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375464 : Forces 13 101 14 [1,3,13,10,8,12,9,6,11,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step375465 : Forces 13 101 14 [1,3,0,10,8,12,9,6,11,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step300205 : Forces 13 101 13 [1,3,0,10,8,12,9,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step375463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375464⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300206 : Forces 13 101 13 [1,3,0,10,8,0,9,6,11,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step208086 : Forces 13 101 12 [1,3,0,10,8,0,9,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step300203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300204⟩, True.intro⟩, True.intro⟩, step300205⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208087 : Forces 13 101 12 [1,3,0,10,8,0,9,6,0,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step132060 : Forces 13 101 11 [1,3,0,10,8,0,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step208083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208084⟩, True.intro⟩, True.intro⟩, step208085⟩, True.intro⟩, True.intro⟩, step208086⟩, step208087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208088 : Forces 13 101 12 [1,3,0,0,8,10,9,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step208089 : Forces 13 101 12 [1,3,11,0,8,10,9,6,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step208090 : Forces 13 101 12 [1,3,0,11,8,10,9,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step300207 : Forces 13 101 13 [1,3,0,0,8,10,9,6,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step300208 : Forces 13 101 13 [1,3,12,0,8,10,9,6,11,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step375466 : Forces 13 101 14 [1,3,0,12,8,10,9,6,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375467 : Forces 13 101 14 [1,3,13,12,8,10,9,6,11,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step375468 : Forces 13 101 14 [1,3,0,12,8,10,9,6,11,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step300209 : Forces 13 101 13 [1,3,0,12,8,10,9,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step375466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375467⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300210 : Forces 13 101 13 [1,3,0,0,8,10,9,6,11,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step208091 : Forces 13 101 12 [1,3,0,0,8,10,9,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step300207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300208⟩, step300209⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208092 : Forces 13 101 12 [1,3,0,0,8,10,9,6,0,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step132061 : Forces 13 101 11 [1,3,0,0,8,10,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step208088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208089⟩, step208090⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208091⟩, step208092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208093 : Forces 13 101 12 [1,3,0,0,8,0,9,6,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step208094 : Forces 13 101 12 [1,3,11,0,8,0,9,6,10,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step300211 : Forces 13 101 13 [1,3,0,11,8,0,9,6,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step300212 : Forces 13 101 13 [1,3,12,11,8,0,9,6,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step375469 : Forces 13 101 14 [1,3,0,11,8,12,9,6,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375470 : Forces 13 101 14 [1,3,13,11,8,12,9,6,10,0,5,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step375471 : Forces 13 101 14 [1,3,0,11,8,12,9,6,10,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step300213 : Forces 13 101 13 [1,3,0,11,8,12,9,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step375469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375470⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300214 : Forces 13 101 13 [1,3,0,11,8,0,9,6,10,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step208095 : Forces 13 101 12 [1,3,0,11,8,0,9,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step300211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300212⟩, True.intro⟩, True.intro⟩, step300213⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300215 : Forces 13 101 13 [1,3,0,0,8,11,9,6,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step300216 : Forces 13 101 13 [1,3,12,0,8,11,9,6,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step300217 : Forces 13 101 13 [1,3,0,12,8,11,9,6,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step300218 : Forces 13 101 13 [1,3,0,0,8,11,9,6,10,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step208096 : Forces 13 101 12 [1,3,0,0,8,11,9,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step300215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300216⟩, step300217⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208097 : Forces 13 101 12 [1,3,0,0,8,0,9,6,10,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step132062 : Forces 13 101 11 [1,3,0,0,8,0,9,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step208093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208094⟩, step208095⟩, True.intro⟩, step208096⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132063 : Forces 13 101 11 [1,3,0,0,8,0,9,6,0,10,5,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step72639 : Forces 13 101 10 [1,3,0,0,8,0,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step132058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132059⟩, step132060⟩, True.intro⟩, step132061⟩, True.intro⟩, True.intro⟩, step132062⟩, step132063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132064 : Forces 13 101 11 [1,3,0,0,8,0,0,6,9,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step208098 : Forces 13 101 12 [1,3,10,0,8,0,0,6,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step300219 : Forces 13 101 13 [1,3,10,11,8,0,0,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step446272 : Forces 13 101 17 [1,3,10,11,8,12,0,6,9,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step446273 : Forces 13 101 17 [1,3,10,11,8,12,16,6,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step446274 : Forces 13 101 17 [1,3,10,11,8,12,0,6,9,16,5,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step437789 : Forces 13 101 16 [1,3,10,11,8,12,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step446272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446273⟩, True.intro⟩, True.intro⟩, step446274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417134 : Forces 13 101 15 [1,3,10,11,8,12,0,6,9,0,5,2] [] Required := by
  refine advance 7 9 ?_ step437789
  decide +kernel

theorem step375472 : Forces 13 101 14 [1,3,10,11,8,12,0,6,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step417134
  decide +kernel

theorem step300220 : Forces 13 101 13 [1,3,10,11,8,12,0,6,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step375472
  decide +kernel

theorem step446275 : Forces 13 101 17 [1,3,10,11,8,0,12,6,9,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step446276 : Forces 13 101 17 [1,3,10,11,8,16,12,6,9,0,5,2] [] Required := by
  refine collision 1 4 4 6 24 ?_
  decide +kernel

theorem step446277 : Forces 13 101 17 [1,3,10,11,8,0,12,6,9,16,5,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step437790 : Forces 13 101 16 [1,3,10,11,8,0,12,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step446275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446276⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417135 : Forces 13 101 15 [1,3,10,11,8,0,12,6,9,0,5,2] [] Required := by
  refine advance 7 9 ?_ step437790
  decide +kernel

theorem step375473 : Forces 13 101 14 [1,3,10,11,8,0,12,6,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step417135
  decide +kernel

theorem step300221 : Forces 13 101 13 [1,3,10,11,8,0,12,6,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step375473
  decide +kernel

theorem step300222 : Forces 13 101 13 [1,3,10,11,8,0,0,6,9,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step208099 : Forces 13 101 12 [1,3,10,11,8,0,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step300219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300220⟩, step300221⟩, True.intro⟩, True.intro⟩, step300222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300223 : Forces 13 101 13 [1,3,10,0,8,11,0,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step446278 : Forces 13 101 17 [1,3,10,12,8,11,0,6,9,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step446279 : Forces 13 101 17 [1,3,10,12,8,11,16,6,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step446280 : Forces 13 101 17 [1,3,10,12,8,11,0,6,9,16,5,2] [] Required := by
  refine collision 2 5 8 11 30 ?_
  decide +kernel

theorem step437791 : Forces 13 101 16 [1,3,10,12,8,11,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step446278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446279⟩, True.intro⟩, True.intro⟩, step446280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417136 : Forces 13 101 15 [1,3,10,12,8,11,0,6,9,0,5,2] [] Required := by
  refine advance 7 9 ?_ step437791
  decide +kernel

theorem step375474 : Forces 13 101 14 [1,3,10,12,8,11,0,6,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step417136
  decide +kernel

theorem step300224 : Forces 13 101 13 [1,3,10,12,8,11,0,6,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step375474
  decide +kernel

theorem step446281 : Forces 13 101 17 [1,3,10,0,8,11,12,6,9,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446282 : Forces 13 101 17 [1,3,10,16,8,11,12,6,9,0,5,2] [] Required := by
  refine collision 0 5 5 9 38 ?_
  decide +kernel

theorem step446283 : Forces 13 101 17 [1,3,10,0,8,11,12,6,9,16,5,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step437792 : Forces 13 101 16 [1,3,10,0,8,11,12,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step446281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446282⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417137 : Forces 13 101 15 [1,3,10,0,8,11,12,6,9,0,5,2] [] Required := by
  refine advance 7 9 ?_ step437792
  decide +kernel

theorem step375475 : Forces 13 101 14 [1,3,10,0,8,11,12,6,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step417137
  decide +kernel

theorem step300225 : Forces 13 101 13 [1,3,10,0,8,11,12,6,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step375475
  decide +kernel

theorem step300226 : Forces 13 101 13 [1,3,10,0,8,11,0,6,9,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step208100 : Forces 13 101 12 [1,3,10,0,8,11,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step300223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step300224⟩, True.intro⟩, True.intro⟩, step300225⟩, True.intro⟩, True.intro⟩, step300226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208101 : Forces 13 101 12 [1,3,10,0,8,0,11,6,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step208102 : Forces 13 101 12 [1,3,10,0,8,0,0,6,9,11,5,2] [] Required := by
  refine priced 9998 [(833,p 0x1344731468a41852082902),(2500,p 0x113463142108)] ?_
  decide +kernel

theorem step132065 : Forces 13 101 11 [1,3,10,0,8,0,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step208098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step208099⟩, True.intro⟩, step208100⟩, step208101⟩, True.intro⟩, True.intro⟩, step208102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208103 : Forces 13 101 12 [1,3,0,10,8,0,0,6,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step208104 : Forces 13 101 12 [1,3,11,10,8,0,0,6,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step300227 : Forces 13 101 13 [1,3,0,10,8,11,0,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step300228 : Forces 13 101 13 [1,3,12,10,8,11,0,6,9,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step300229 : Forces 13 101 13 [1,3,0,10,8,11,12,6,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step300230 : Forces 13 101 13 [1,3,0,10,8,11,0,6,9,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step208105 : Forces 13 101 12 [1,3,0,10,8,11,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step300227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300228⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300229⟩, True.intro⟩, True.intro⟩, step300230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300231 : Forces 13 101 13 [1,3,0,10,8,0,11,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step300232 : Forces 13 101 13 [1,3,12,10,8,0,11,6,9,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step375476 : Forces 13 101 14 [1,3,0,10,8,12,11,6,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375477 : Forces 13 101 14 [1,3,13,10,8,12,11,6,9,0,5,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step375478 : Forces 13 101 14 [1,3,0,10,8,12,11,6,9,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step300233 : Forces 13 101 13 [1,3,0,10,8,12,11,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step375476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375477⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300234 : Forces 13 101 13 [1,3,0,10,8,0,11,6,9,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step208106 : Forces 13 101 12 [1,3,0,10,8,0,11,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step300231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300232⟩, True.intro⟩, True.intro⟩, step300233⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208107 : Forces 13 101 12 [1,3,0,10,8,0,0,6,9,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step132066 : Forces 13 101 11 [1,3,0,10,8,0,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step208103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208104⟩, True.intro⟩, True.intro⟩, step208105⟩, step208106⟩, True.intro⟩, True.intro⟩, step208107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208108 : Forces 13 101 12 [1,3,0,0,8,10,0,6,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step208109 : Forces 13 101 12 [1,3,11,0,8,10,0,6,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step300235 : Forces 13 101 13 [1,3,0,11,8,10,0,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step300236 : Forces 13 101 13 [1,3,12,11,8,10,0,6,9,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step300237 : Forces 13 101 13 [1,3,0,11,8,10,12,6,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step300238 : Forces 13 101 13 [1,3,0,11,8,10,0,6,9,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step208110 : Forces 13 101 12 [1,3,0,11,8,10,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step300235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300236⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300237⟩, True.intro⟩, True.intro⟩, step300238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300239 : Forces 13 101 13 [1,3,0,0,8,10,11,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step300240 : Forces 13 101 13 [1,3,12,0,8,10,11,6,9,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step375479 : Forces 13 101 14 [1,3,0,12,8,10,11,6,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375480 : Forces 13 101 14 [1,3,13,12,8,10,11,6,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step375481 : Forces 13 101 14 [1,3,0,12,8,10,11,6,9,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step300241 : Forces 13 101 13 [1,3,0,12,8,10,11,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step375479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375480⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300242 : Forces 13 101 13 [1,3,0,0,8,10,11,6,9,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step208111 : Forces 13 101 12 [1,3,0,0,8,10,11,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step300239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300240⟩, step300241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208112 : Forces 13 101 12 [1,3,0,0,8,10,0,6,9,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step132067 : Forces 13 101 11 [1,3,0,0,8,10,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step208108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208109⟩, step208110⟩, True.intro⟩, True.intro⟩, step208111⟩, True.intro⟩, True.intro⟩, step208112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208113 : Forces 13 101 12 [1,3,0,0,8,0,10,6,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step208114 : Forces 13 101 12 [1,3,11,0,8,0,10,6,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step300243 : Forces 13 101 13 [1,3,0,11,8,0,10,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step300244 : Forces 13 101 13 [1,3,12,11,8,0,10,6,9,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step375482 : Forces 13 101 14 [1,3,0,11,8,12,10,6,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375483 : Forces 13 101 14 [1,3,13,11,8,12,10,6,9,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step375484 : Forces 13 101 14 [1,3,0,11,8,12,10,6,9,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step300245 : Forces 13 101 13 [1,3,0,11,8,12,10,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step375482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375483⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300246 : Forces 13 101 13 [1,3,0,11,8,0,10,6,9,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step208115 : Forces 13 101 12 [1,3,0,11,8,0,10,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step300243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300244⟩, True.intro⟩, True.intro⟩, step300245⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300247 : Forces 13 101 13 [1,3,0,0,8,11,10,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step300248 : Forces 13 101 13 [1,3,12,0,8,11,10,6,9,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step375485 : Forces 13 101 14 [1,3,0,12,8,11,10,6,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375486 : Forces 13 101 14 [1,3,13,12,8,11,10,6,9,0,5,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step375487 : Forces 13 101 14 [1,3,0,12,8,11,10,6,9,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step300249 : Forces 13 101 13 [1,3,0,12,8,11,10,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step375485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375486⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300250 : Forces 13 101 13 [1,3,0,0,8,11,10,6,9,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step208116 : Forces 13 101 12 [1,3,0,0,8,11,10,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step300247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300248⟩, step300249⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208117 : Forces 13 101 12 [1,3,0,0,8,0,10,6,9,11,5,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step132068 : Forces 13 101 11 [1,3,0,0,8,0,10,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step208113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208114⟩, step208115⟩, True.intro⟩, step208116⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132069 : Forces 13 101 11 [1,3,0,0,8,0,0,6,9,10,5,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step72640 : Forces 13 101 10 [1,3,0,0,8,0,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step132064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132065⟩, step132066⟩, True.intro⟩, step132067⟩, step132068⟩, True.intro⟩, True.intro⟩, step132069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132070 : Forces 13 101 11 [1,3,0,0,8,0,0,6,0,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step132071 : Forces 13 101 11 [1,3,10,0,8,0,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step208118 : Forces 13 101 12 [1,3,0,10,8,0,0,6,0,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step208119 : Forces 13 101 12 [1,3,11,10,8,0,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step300251 : Forces 13 101 13 [1,3,0,10,8,11,0,6,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step300252 : Forces 13 101 13 [1,3,12,10,8,11,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step300253 : Forces 13 101 13 [1,3,0,10,8,11,12,6,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step300254 : Forces 13 101 13 [1,3,0,10,8,11,0,6,12,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step208120 : Forces 13 101 12 [1,3,0,10,8,11,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step300251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300252⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300253⟩, True.intro⟩, step300254⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300255 : Forces 13 101 13 [1,3,0,10,8,0,11,6,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step300256 : Forces 13 101 13 [1,3,12,10,8,0,11,6,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step375488 : Forces 13 101 14 [1,3,0,10,8,12,11,6,0,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step375489 : Forces 13 101 14 [1,3,13,10,8,12,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step375490 : Forces 13 101 14 [1,3,0,10,8,12,11,6,13,9,5,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step300257 : Forces 13 101 13 [1,3,0,10,8,12,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step375488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375489⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375490⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300258 : Forces 13 101 13 [1,3,0,10,8,0,11,6,12,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step208121 : Forces 13 101 12 [1,3,0,10,8,0,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step300255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300256⟩, True.intro⟩, True.intro⟩, step300257⟩, True.intro⟩, True.intro⟩, step300258⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300259 : Forces 13 101 13 [1,3,0,10,8,0,0,6,11,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step300260 : Forces 13 101 13 [1,3,12,10,8,0,0,6,11,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step300261 : Forces 13 101 13 [1,3,0,10,8,12,0,6,11,9,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step300262 : Forces 13 101 13 [1,3,0,10,8,0,12,6,11,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step208122 : Forces 13 101 12 [1,3,0,10,8,0,0,6,11,9,5,2] [] Required := by
  refine splitGap ?_ step300259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300260⟩, True.intro⟩, True.intro⟩, step300261⟩, step300262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132072 : Forces 13 101 11 [1,3,0,10,8,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step208118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208119⟩, True.intro⟩, True.intro⟩, step208120⟩, step208121⟩, True.intro⟩, step208122⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208123 : Forces 13 101 12 [1,3,0,0,8,10,0,6,0,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step208124 : Forces 13 101 12 [1,3,11,0,8,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step300263 : Forces 13 101 13 [1,3,0,11,8,10,0,6,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step300264 : Forces 13 101 13 [1,3,12,11,8,10,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step300265 : Forces 13 101 13 [1,3,0,11,8,10,12,6,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step300266 : Forces 13 101 13 [1,3,0,11,8,10,0,6,12,9,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step208125 : Forces 13 101 12 [1,3,0,11,8,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step300263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300264⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300265⟩, True.intro⟩, step300266⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300267 : Forces 13 101 13 [1,3,0,0,8,10,11,6,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step300268 : Forces 13 101 13 [1,3,12,0,8,10,11,6,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step375491 : Forces 13 101 14 [1,3,0,12,8,10,11,6,0,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step375492 : Forces 13 101 14 [1,3,13,12,8,10,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step375493 : Forces 13 101 14 [1,3,0,12,8,10,11,6,13,9,5,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step300269 : Forces 13 101 13 [1,3,0,12,8,10,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step375491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375492⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375493⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300270 : Forces 13 101 13 [1,3,0,0,8,10,11,6,12,9,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step208126 : Forces 13 101 12 [1,3,0,0,8,10,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step300267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300268⟩, step300269⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300270⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300271 : Forces 13 101 13 [1,3,0,0,8,10,0,6,11,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step300272 : Forces 13 101 13 [1,3,12,0,8,10,0,6,11,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step300273 : Forces 13 101 13 [1,3,0,12,8,10,0,6,11,9,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step300274 : Forces 13 101 13 [1,3,0,0,8,10,12,6,11,9,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step208127 : Forces 13 101 12 [1,3,0,0,8,10,0,6,11,9,5,2] [] Required := by
  refine splitGap ?_ step300271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300272⟩, step300273⟩, True.intro⟩, True.intro⟩, step300274⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132073 : Forces 13 101 11 [1,3,0,0,8,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step208123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208124⟩, step208125⟩, True.intro⟩, True.intro⟩, step208126⟩, True.intro⟩, step208127⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132074 : Forces 13 101 11 [1,3,0,0,8,0,10,6,0,9,5,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step132075 : Forces 13 101 11 [1,3,0,0,8,0,0,6,10,9,5,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step72641 : Forces 13 101 10 [1,3,0,0,8,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step132070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132071⟩, step132072⟩, True.intro⟩, step132073⟩, step132074⟩, True.intro⟩, step132075⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33667 : Forces 13 101 9 [1,3,0,0,8,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step72635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72636⟩, step72637⟩, True.intro⟩, step72638⟩, step72639⟩, True.intro⟩, step72640⟩, step72641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72642 : Forces 13 101 10 [1,3,0,0,0,8,0,6,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
