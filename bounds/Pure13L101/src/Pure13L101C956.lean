import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step71614 : Forces 13 101 10 [1,3,0,0,7,0,0,0,5,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step129838 : Forces 13 101 11 [1,3,9,0,7,0,0,0,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step129839 : Forces 13 101 11 [1,3,9,10,7,0,0,0,5,0,6,2] [] Required := by
  refine priced 9999 [(769,p 0x3262925534473143188),(769,p 0x3262924d34473143188),(770,p 0x99e318c)] ?_
  decide +kernel

theorem step204704 : Forces 13 101 12 [1,3,9,0,7,10,0,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step204705 : Forces 13 101 12 [1,3,9,11,7,10,0,0,5,0,6,2] [] Required := by
  refine priced 10002 [(714,p 0xc98a4974c939839ca),(715,p 0xc98a4934c839839ca),(714,p 0x2239ce)] ?_
  decide +kernel

theorem step416178 : Forces 13 101 15 [1,3,9,0,7,10,11,0,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step416179 : Forces 13 101 15 [1,3,9,14,7,10,11,0,5,0,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step437145 : Forces 13 101 16 [1,3,9,0,7,10,11,14,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437146 : Forces 13 101 16 [1,3,9,15,7,10,11,14,5,0,6,2] [] Required := by
  refine collision 0 5 5 8 35 ?_
  decide +kernel

theorem step437147 : Forces 13 101 16 [1,3,9,0,7,10,11,14,5,15,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step416180 : Forces 13 101 15 [1,3,9,0,7,10,11,14,5,0,6,2] [] Required := by
  refine splitGap ?_ step437145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437148 : Forces 13 101 16 [1,3,9,0,7,10,11,0,5,14,6,2] [15] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step437149 : Forces 13 101 16 [1,3,9,15,7,10,11,0,5,14,6,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step437150 : Forces 13 101 16 [1,3,9,0,7,10,11,15,5,14,6,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step416181 : Forces 13 101 15 [1,3,9,0,7,10,11,0,5,14,6,2] [] Required := by
  refine splitGap ?_ step437148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437149⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437150⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373187 : Forces 13 101 14 [1,3,9,0,7,10,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step416178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416179⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416180⟩, True.intro⟩, step416181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295768 : Forces 13 101 13 [1,3,9,0,7,10,11,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step373187
  decide +kernel

theorem step204706 : Forces 13 101 12 [1,3,9,0,7,10,11,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step295768
  decide +kernel

theorem step204707 : Forces 13 101 12 [1,3,9,0,7,10,0,11,5,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step204708 : Forces 13 101 12 [1,3,9,0,7,10,0,0,5,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step129840 : Forces 13 101 11 [1,3,9,0,7,10,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step204704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step204705⟩, True.intro⟩, True.intro⟩, step204706⟩, step204707⟩, True.intro⟩, step204708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204709 : Forces 13 101 12 [1,3,9,0,7,0,10,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step204710 : Forces 13 101 12 [1,3,9,11,7,0,10,0,5,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e4473143188),(834,p 0xc98a49325071e318a),(2500,p 0x8420318c)] ?_
  decide +kernel

theorem step416182 : Forces 13 101 15 [1,3,9,0,7,11,10,0,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step416183 : Forces 13 101 15 [1,3,9,14,7,11,10,0,5,0,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step437151 : Forces 13 101 16 [1,3,9,0,7,11,10,14,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437152 : Forces 13 101 16 [1,3,9,15,7,11,10,14,5,0,6,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step437153 : Forces 13 101 16 [1,3,9,0,7,11,10,14,5,15,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step416184 : Forces 13 101 15 [1,3,9,0,7,11,10,14,5,0,6,2] [] Required := by
  refine splitGap ?_ step437151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437152⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437154 : Forces 13 101 16 [1,3,9,0,7,11,10,0,5,14,6,2] [15] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step437155 : Forces 13 101 16 [1,3,9,15,7,11,10,0,5,14,6,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step437156 : Forces 13 101 16 [1,3,9,0,7,11,10,15,5,14,6,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step416185 : Forces 13 101 15 [1,3,9,0,7,11,10,0,5,14,6,2] [] Required := by
  refine splitGap ?_ step437154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437155⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373188 : Forces 13 101 14 [1,3,9,0,7,11,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step416182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416183⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416184⟩, True.intro⟩, step416185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295769 : Forces 13 101 13 [1,3,9,0,7,11,10,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step373188
  decide +kernel

theorem step204711 : Forces 13 101 12 [1,3,9,0,7,11,10,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step295769
  decide +kernel

theorem step416186 : Forces 13 101 15 [1,3,9,0,7,0,10,11,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step416187 : Forces 13 101 15 [1,3,9,14,7,0,10,11,5,0,6,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step416188 : Forces 13 101 15 [1,3,9,0,7,14,10,11,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step437157 : Forces 13 101 16 [1,3,9,0,7,0,10,11,5,14,6,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step437158 : Forces 13 101 16 [1,3,9,15,7,0,10,11,5,14,6,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step437159 : Forces 13 101 16 [1,3,9,0,7,15,10,11,5,14,6,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step416189 : Forces 13 101 15 [1,3,9,0,7,0,10,11,5,14,6,2] [] Required := by
  refine splitGap ?_ step437157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437158⟩, True.intro⟩, step437159⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373189 : Forces 13 101 14 [1,3,9,0,7,0,10,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step416186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416187⟩, True.intro⟩, step416188⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295770 : Forces 13 101 13 [1,3,9,0,7,0,10,11,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step373189
  decide +kernel

theorem step204712 : Forces 13 101 12 [1,3,9,0,7,0,10,11,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step295770
  decide +kernel

theorem step204713 : Forces 13 101 12 [1,3,9,0,7,0,10,0,5,11,6,2] [] Required := by
  refine priced 5 [(1,p 0x264a0e3c731458841842082102),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step129841 : Forces 13 101 11 [1,3,9,0,7,0,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step204709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step204710⟩, True.intro⟩, step204711⟩, True.intro⟩, step204712⟩, True.intro⟩, step204713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129842 : Forces 13 101 11 [1,3,9,0,7,0,0,10,5,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x52943c63182108)] ?_
  decide +kernel

theorem step129843 : Forces 13 101 11 [1,3,9,0,7,0,0,0,5,10,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x4cf3463142908),(3334,p 0x113c63182108)] ?_
  decide +kernel

theorem step71615 : Forces 13 101 10 [1,3,9,0,7,0,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step129838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129839⟩, True.intro⟩, step129840⟩, step129841⟩, step129842⟩, True.intro⟩, step129843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129844 : Forces 13 101 11 [1,3,0,9,7,0,0,0,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step129845 : Forces 13 101 11 [1,3,10,9,7,0,0,0,5,0,6,2] [] Required := by
  refine priced 9999 [(769,p 0x3262925534473143188),(769,p 0x3262924d34473143188),(770,p 0x99e318c)] ?_
  decide +kernel

theorem step204714 : Forces 13 101 12 [1,3,0,9,7,10,0,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step204715 : Forces 13 101 12 [1,3,11,9,7,10,0,0,5,0,6,2] [] Required := by
  refine priced 10002 [(714,p 0xc98a4974c939839ca),(715,p 0xc98a4934c839839ca),(714,p 0x2239ce)] ?_
  decide +kernel

theorem step295771 : Forces 13 101 13 [1,3,0,9,7,10,11,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step295772 : Forces 13 101 13 [1,3,12,9,7,10,11,0,5,0,6,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step295773 : Forces 13 101 13 [1,3,0,9,7,10,11,12,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step295774 : Forces 13 101 13 [1,3,0,9,7,10,11,0,5,12,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step204716 : Forces 13 101 12 [1,3,0,9,7,10,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step295771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295772⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295773⟩, True.intro⟩, step295774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204717 : Forces 13 101 12 [1,3,0,9,7,10,0,11,5,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step204718 : Forces 13 101 12 [1,3,0,9,7,10,0,0,5,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step129846 : Forces 13 101 11 [1,3,0,9,7,10,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step204714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204715⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204716⟩, step204717⟩, True.intro⟩, step204718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204719 : Forces 13 101 12 [1,3,0,9,7,0,10,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step204720 : Forces 13 101 12 [1,3,11,9,7,0,10,0,5,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step295775 : Forces 13 101 13 [1,3,0,9,7,11,10,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step295776 : Forces 13 101 13 [1,3,12,9,7,11,10,0,5,0,6,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step295777 : Forces 13 101 13 [1,3,0,9,7,11,10,12,5,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step295778 : Forces 13 101 13 [1,3,0,9,7,11,10,0,5,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step204721 : Forces 13 101 12 [1,3,0,9,7,11,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step295775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295777⟩, True.intro⟩, step295778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204722 : Forces 13 101 12 [1,3,0,9,7,0,10,11,5,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step204723 : Forces 13 101 12 [1,3,0,9,7,0,10,0,5,11,6,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step129847 : Forces 13 101 11 [1,3,0,9,7,0,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step204719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204720⟩, True.intro⟩, True.intro⟩, step204721⟩, True.intro⟩, step204722⟩, True.intro⟩, step204723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204724 : Forces 13 101 12 [1,3,0,9,7,0,0,10,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step204725 : Forces 13 101 12 [1,3,11,9,7,0,0,10,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step295779 : Forces 13 101 13 [1,3,0,9,7,11,0,10,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step295780 : Forces 13 101 13 [1,3,12,9,7,11,0,10,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step295781 : Forces 13 101 13 [1,3,0,9,7,11,12,10,5,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step295782 : Forces 13 101 13 [1,3,0,9,7,11,0,10,5,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step204726 : Forces 13 101 12 [1,3,0,9,7,11,0,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step295779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295780⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295781⟩, True.intro⟩, True.intro⟩, step295782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295783 : Forces 13 101 13 [1,3,0,9,7,0,11,10,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step295784 : Forces 13 101 13 [1,3,12,9,7,0,11,10,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step373190 : Forces 13 101 14 [1,3,0,9,7,12,11,10,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step373191 : Forces 13 101 14 [1,3,13,9,7,12,11,10,5,0,6,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step373192 : Forces 13 101 14 [1,3,0,9,7,12,11,10,5,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step295785 : Forces 13 101 13 [1,3,0,9,7,12,11,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step373190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373191⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373193 : Forces 13 101 14 [1,3,0,9,7,0,11,10,5,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step373194 : Forces 13 101 14 [1,3,13,9,7,0,11,10,5,12,6,2] [] Required := by
  refine collision 1 4 8 12 25 ?_
  decide +kernel

theorem step373195 : Forces 13 101 14 [1,3,0,9,7,13,11,10,5,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step295786 : Forces 13 101 13 [1,3,0,9,7,0,11,10,5,12,6,2] [] Required := by
  refine splitGap ?_ step373193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373194⟩, True.intro⟩, True.intro⟩, step373195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204727 : Forces 13 101 12 [1,3,0,9,7,0,11,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step295783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295784⟩, True.intro⟩, True.intro⟩, step295785⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204728 : Forces 13 101 12 [1,3,0,9,7,0,0,10,5,11,6,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step129848 : Forces 13 101 11 [1,3,0,9,7,0,0,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step204724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204725⟩, True.intro⟩, True.intro⟩, step204726⟩, step204727⟩, True.intro⟩, True.intro⟩, step204728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129849 : Forces 13 101 11 [1,3,0,9,7,0,0,0,5,10,6,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step71616 : Forces 13 101 10 [1,3,0,9,7,0,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step129844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129845⟩, True.intro⟩, True.intro⟩, step129846⟩, step129847⟩, step129848⟩, True.intro⟩, step129849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129850 : Forces 13 101 11 [1,3,0,0,7,9,0,0,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step204729 : Forces 13 101 12 [1,3,10,0,7,9,0,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step204730 : Forces 13 101 12 [1,3,10,11,7,9,0,0,5,0,6,2] [] Required := by
  refine priced 10000 [(667,p 0x19314932992730839439c8),(666,p 0xc98a4934c839839ca)] ?_
  decide +kernel

theorem step295787 : Forces 13 101 13 [1,3,10,0,7,9,11,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step437160 : Forces 13 101 16 [1,3,10,12,7,9,11,0,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step437161 : Forces 13 101 16 [1,3,10,12,7,9,11,15,5,0,6,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step437162 : Forces 13 101 16 [1,3,10,12,7,9,11,0,5,15,6,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step416190 : Forces 13 101 15 [1,3,10,12,7,9,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step437160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437161⟩, True.intro⟩, step437162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373196 : Forces 13 101 14 [1,3,10,12,7,9,11,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step416190
  decide +kernel

theorem step295788 : Forces 13 101 13 [1,3,10,12,7,9,11,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step373196
  decide +kernel

theorem step437163 : Forces 13 101 16 [1,3,10,0,7,9,11,12,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437164 : Forces 13 101 16 [1,3,10,15,7,9,11,12,5,0,6,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step437165 : Forces 13 101 16 [1,3,10,0,7,9,11,12,5,15,6,2] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step416191 : Forces 13 101 15 [1,3,10,0,7,9,11,12,5,0,6,2] [] Required := by
  refine splitGap ?_ step437163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437164⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373197 : Forces 13 101 14 [1,3,10,0,7,9,11,12,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step416191
  decide +kernel

theorem step295789 : Forces 13 101 13 [1,3,10,0,7,9,11,12,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step373197
  decide +kernel

theorem step295790 : Forces 13 101 13 [1,3,10,0,7,9,11,0,5,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step204731 : Forces 13 101 12 [1,3,10,0,7,9,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step295787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step295788⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295789⟩, True.intro⟩, step295790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204732 : Forces 13 101 12 [1,3,10,0,7,9,0,11,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step204733 : Forces 13 101 12 [1,3,10,0,7,9,0,0,5,11,6,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step129851 : Forces 13 101 11 [1,3,10,0,7,9,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step204729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step204730⟩, True.intro⟩, True.intro⟩, step204731⟩, step204732⟩, True.intro⟩, step204733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204734 : Forces 13 101 12 [1,3,0,10,7,9,0,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step204735 : Forces 13 101 12 [1,3,11,10,7,9,0,0,5,0,6,2] [] Required := by
  refine priced 10000 [(667,p 0x19314932992730839439c8),(666,p 0xc98a4934c839839ca)] ?_
  decide +kernel

theorem step295791 : Forces 13 101 13 [1,3,0,10,7,9,11,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step295792 : Forces 13 101 13 [1,3,12,10,7,9,11,0,5,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step295793 : Forces 13 101 13 [1,3,0,10,7,9,11,12,5,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step295794 : Forces 13 101 13 [1,3,0,10,7,9,11,0,5,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step204736 : Forces 13 101 12 [1,3,0,10,7,9,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step295791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295792⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295793⟩, True.intro⟩, step295794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204737 : Forces 13 101 12 [1,3,0,10,7,9,0,11,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step204738 : Forces 13 101 12 [1,3,0,10,7,9,0,0,5,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step129852 : Forces 13 101 11 [1,3,0,10,7,9,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step204734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204735⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204736⟩, step204737⟩, True.intro⟩, step204738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204739 : Forces 13 101 12 [1,3,0,0,7,9,10,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step295795 : Forces 13 101 13 [1,3,11,0,7,9,10,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step295796 : Forces 13 101 13 [1,3,11,12,7,9,10,0,5,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step373198 : Forces 13 101 14 [1,3,11,0,7,9,10,12,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step373199 : Forces 13 101 14 [1,3,11,13,7,9,10,12,5,0,6,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step373200 : Forces 13 101 14 [1,3,11,0,7,9,10,12,5,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step295797 : Forces 13 101 13 [1,3,11,0,7,9,10,12,5,0,6,2] [] Required := by
  refine splitGap ?_ step373198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373199⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373201 : Forces 13 101 14 [1,3,11,0,7,9,10,0,5,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step373202 : Forces 13 101 14 [1,3,11,13,7,9,10,0,5,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step373203 : Forces 13 101 14 [1,3,11,0,7,9,10,13,5,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step295798 : Forces 13 101 13 [1,3,11,0,7,9,10,0,5,12,6,2] [] Required := by
  refine splitGap ?_ step373201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373202⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373203⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204740 : Forces 13 101 12 [1,3,11,0,7,9,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step295795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step295796⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295797⟩, True.intro⟩, step295798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295799 : Forces 13 101 13 [1,3,0,11,7,9,10,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step295800 : Forces 13 101 13 [1,3,12,11,7,9,10,0,5,0,6,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step295801 : Forces 13 101 13 [1,3,0,11,7,9,10,12,5,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step295802 : Forces 13 101 13 [1,3,0,11,7,9,10,0,5,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step204741 : Forces 13 101 12 [1,3,0,11,7,9,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step295799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295800⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295801⟩, True.intro⟩, step295802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204742 : Forces 13 101 12 [1,3,0,0,7,9,10,11,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step204743 : Forces 13 101 12 [1,3,0,0,7,9,10,0,5,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step129853 : Forces 13 101 11 [1,3,0,0,7,9,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step204739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204740⟩, step204741⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204742⟩, True.intro⟩, step204743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204744 : Forces 13 101 12 [1,3,0,0,7,9,0,10,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step204745 : Forces 13 101 12 [1,3,11,0,7,9,0,10,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step295803 : Forces 13 101 13 [1,3,0,11,7,9,0,10,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step295804 : Forces 13 101 13 [1,3,12,11,7,9,0,10,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step295805 : Forces 13 101 13 [1,3,0,11,7,9,12,10,5,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step295806 : Forces 13 101 13 [1,3,0,11,7,9,0,10,5,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step204746 : Forces 13 101 12 [1,3,0,11,7,9,0,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step295803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295804⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295805⟩, True.intro⟩, True.intro⟩, step295806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295807 : Forces 13 101 13 [1,3,0,0,7,9,11,10,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step295808 : Forces 13 101 13 [1,3,12,0,7,9,11,10,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step373204 : Forces 13 101 14 [1,3,0,12,7,9,11,10,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step373205 : Forces 13 101 14 [1,3,13,12,7,9,11,10,5,0,6,2] [] Required := by
  refine collision 1 5 5 9 35 ?_
  decide +kernel

theorem step373206 : Forces 13 101 14 [1,3,0,12,7,9,11,10,5,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step295809 : Forces 13 101 13 [1,3,0,12,7,9,11,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step373204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295810 : Forces 13 101 13 [1,3,0,0,7,9,11,10,5,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step204747 : Forces 13 101 12 [1,3,0,0,7,9,11,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step295807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295808⟩, step295809⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204748 : Forces 13 101 12 [1,3,0,0,7,9,0,10,5,11,6,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step129854 : Forces 13 101 11 [1,3,0,0,7,9,0,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step204744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204745⟩, step204746⟩, True.intro⟩, True.intro⟩, step204747⟩, True.intro⟩, True.intro⟩, step204748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129855 : Forces 13 101 11 [1,3,0,0,7,9,0,0,5,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step71617 : Forces 13 101 10 [1,3,0,0,7,9,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step129850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129851⟩, step129852⟩, True.intro⟩, True.intro⟩, step129853⟩, step129854⟩, True.intro⟩, step129855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129856 : Forces 13 101 11 [1,3,0,0,7,0,9,0,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step204749 : Forces 13 101 12 [1,3,10,0,7,0,9,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step204750 : Forces 13 101 12 [1,3,10,11,7,0,9,0,5,0,6,2] [] Required := by
  refine priced 10003 [(1429,p 0x1931492a4a0e4473143188),(1428,p 0x8420318c)] ?_
  decide +kernel

theorem step295811 : Forces 13 101 13 [1,3,10,0,7,11,9,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step437166 : Forces 13 101 16 [1,3,10,12,7,11,9,0,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step437167 : Forces 13 101 16 [1,3,10,12,7,11,9,15,5,0,6,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step437168 : Forces 13 101 16 [1,3,10,12,7,11,9,0,5,15,6,2] [] Required := by
  refine collision 0 4 8 11 26 ?_
  decide +kernel

theorem step416192 : Forces 13 101 15 [1,3,10,12,7,11,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step437166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437167⟩, True.intro⟩, step437168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373207 : Forces 13 101 14 [1,3,10,12,7,11,9,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step416192
  decide +kernel

theorem step295812 : Forces 13 101 13 [1,3,10,12,7,11,9,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step373207
  decide +kernel

theorem step437169 : Forces 13 101 16 [1,3,10,0,7,11,9,12,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437170 : Forces 13 101 16 [1,3,10,15,7,11,9,12,5,0,6,2] [] Required := by
  refine collision 2 5 5 8 32 ?_
  decide +kernel

theorem step437171 : Forces 13 101 16 [1,3,10,0,7,11,9,12,5,15,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step416193 : Forces 13 101 15 [1,3,10,0,7,11,9,12,5,0,6,2] [] Required := by
  refine splitGap ?_ step437169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437170⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373208 : Forces 13 101 14 [1,3,10,0,7,11,9,12,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step416193
  decide +kernel

theorem step295813 : Forces 13 101 13 [1,3,10,0,7,11,9,12,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step373208
  decide +kernel

theorem step295814 : Forces 13 101 13 [1,3,10,0,7,11,9,0,5,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step204751 : Forces 13 101 12 [1,3,10,0,7,11,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step295811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step295812⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295813⟩, True.intro⟩, step295814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295815 : Forces 13 101 13 [1,3,10,0,7,0,9,11,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step295816 : Forces 13 101 13 [1,3,10,12,7,0,9,11,5,0,6,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step437172 : Forces 13 101 16 [1,3,10,0,7,12,9,11,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437173 : Forces 13 101 16 [1,3,10,15,7,12,9,11,5,0,6,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step437174 : Forces 13 101 16 [1,3,10,0,7,12,9,11,5,15,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step416194 : Forces 13 101 15 [1,3,10,0,7,12,9,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step437172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437173⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373209 : Forces 13 101 14 [1,3,10,0,7,12,9,11,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step416194
  decide +kernel

theorem step295817 : Forces 13 101 13 [1,3,10,0,7,12,9,11,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step373209
  decide +kernel

theorem step295818 : Forces 13 101 13 [1,3,10,0,7,0,9,11,5,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step204752 : Forces 13 101 12 [1,3,10,0,7,0,9,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step295815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step295816⟩, True.intro⟩, step295817⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204753 : Forces 13 101 12 [1,3,10,0,7,0,9,0,5,11,6,2] [] Required := by
  refine priced 3 [(1,p 0x990838f18c5162106)] ?_
  decide +kernel

theorem step129857 : Forces 13 101 11 [1,3,10,0,7,0,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step204749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step204750⟩, True.intro⟩, step204751⟩, True.intro⟩, step204752⟩, True.intro⟩, step204753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204754 : Forces 13 101 12 [1,3,0,10,7,0,9,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step295819 : Forces 13 101 13 [1,3,11,10,7,0,9,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step295820 : Forces 13 101 13 [1,3,11,10,7,12,9,0,5,0,6,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step295821 : Forces 13 101 13 [1,3,11,10,7,0,9,12,5,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step295822 : Forces 13 101 13 [1,3,11,10,7,0,9,0,5,12,6,2] [] Required := by
  refine collision 0 4 8 12 25 ?_
  decide +kernel

theorem step204755 : Forces 13 101 12 [1,3,11,10,7,0,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step295819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295820⟩, True.intro⟩, step295821⟩, True.intro⟩, step295822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295823 : Forces 13 101 13 [1,3,0,10,7,11,9,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step373210 : Forces 13 101 14 [1,3,12,10,7,11,9,0,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step373211 : Forces 13 101 14 [1,3,12,10,7,11,9,13,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step373212 : Forces 13 101 14 [1,3,12,10,7,11,9,0,5,13,6,2] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step295824 : Forces 13 101 13 [1,3,12,10,7,11,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step373210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373211⟩, True.intro⟩, step373212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295825 : Forces 13 101 13 [1,3,0,10,7,11,9,12,5,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step295826 : Forces 13 101 13 [1,3,0,10,7,11,9,0,5,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step204756 : Forces 13 101 12 [1,3,0,10,7,11,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step295823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295824⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295825⟩, True.intro⟩, step295826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295827 : Forces 13 101 13 [1,3,0,10,7,0,9,11,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step295828 : Forces 13 101 13 [1,3,12,10,7,0,9,11,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step373213 : Forces 13 101 14 [1,3,0,10,7,12,9,11,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step373214 : Forces 13 101 14 [1,3,13,10,7,12,9,11,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step373215 : Forces 13 101 14 [1,3,0,10,7,12,9,11,5,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step295829 : Forces 13 101 13 [1,3,0,10,7,12,9,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step373213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373214⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295830 : Forces 13 101 13 [1,3,0,10,7,0,9,11,5,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step204757 : Forces 13 101 12 [1,3,0,10,7,0,9,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step295827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295828⟩, True.intro⟩, True.intro⟩, step295829⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204758 : Forces 13 101 12 [1,3,0,10,7,0,9,0,5,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step129858 : Forces 13 101 11 [1,3,0,10,7,0,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step204754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204755⟩, True.intro⟩, True.intro⟩, step204756⟩, True.intro⟩, step204757⟩, True.intro⟩, step204758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204759 : Forces 13 101 12 [1,3,0,0,7,10,9,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step295831 : Forces 13 101 13 [1,3,11,0,7,10,9,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step295832 : Forces 13 101 13 [1,3,11,12,7,10,9,0,5,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step295833 : Forces 13 101 13 [1,3,11,0,7,10,9,12,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step295834 : Forces 13 101 13 [1,3,11,0,7,10,9,0,5,12,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step204760 : Forces 13 101 12 [1,3,11,0,7,10,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step295831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step295832⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295833⟩, True.intro⟩, step295834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295835 : Forces 13 101 13 [1,3,0,11,7,10,9,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step295836 : Forces 13 101 13 [1,3,12,11,7,10,9,0,5,0,6,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step295837 : Forces 13 101 13 [1,3,0,11,7,10,9,12,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step295838 : Forces 13 101 13 [1,3,0,11,7,10,9,0,5,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step204761 : Forces 13 101 12 [1,3,0,11,7,10,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step295835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295836⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295837⟩, True.intro⟩, step295838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295839 : Forces 13 101 13 [1,3,0,0,7,10,9,11,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step295840 : Forces 13 101 13 [1,3,12,0,7,10,9,11,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step295841 : Forces 13 101 13 [1,3,0,12,7,10,9,11,5,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step295842 : Forces 13 101 13 [1,3,0,0,7,10,9,11,5,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step204762 : Forces 13 101 12 [1,3,0,0,7,10,9,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step295839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295840⟩, step295841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204763 : Forces 13 101 12 [1,3,0,0,7,10,9,0,5,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step129859 : Forces 13 101 11 [1,3,0,0,7,10,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step204759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204760⟩, step204761⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204762⟩, True.intro⟩, step204763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204764 : Forces 13 101 12 [1,3,0,0,7,0,9,10,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step204765 : Forces 13 101 12 [1,3,11,0,7,0,9,10,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step295843 : Forces 13 101 13 [1,3,0,11,7,0,9,10,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step295844 : Forces 13 101 13 [1,3,12,11,7,0,9,10,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step295845 : Forces 13 101 13 [1,3,0,11,7,12,9,10,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step295846 : Forces 13 101 13 [1,3,0,11,7,0,9,10,5,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step204766 : Forces 13 101 12 [1,3,0,11,7,0,9,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step295843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295844⟩, True.intro⟩, True.intro⟩, step295845⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295847 : Forces 13 101 13 [1,3,0,0,7,11,9,10,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step295848 : Forces 13 101 13 [1,3,12,0,7,11,9,10,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step295849 : Forces 13 101 13 [1,3,0,12,7,11,9,10,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step295850 : Forces 13 101 13 [1,3,0,0,7,11,9,10,5,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step204767 : Forces 13 101 12 [1,3,0,0,7,11,9,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step295847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295848⟩, step295849⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204768 : Forces 13 101 12 [1,3,0,0,7,0,9,10,5,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step129860 : Forces 13 101 11 [1,3,0,0,7,0,9,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step204764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204765⟩, step204766⟩, True.intro⟩, step204767⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204769 : Forces 13 101 12 [1,3,0,0,7,0,9,0,5,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step204770 : Forces 13 101 12 [1,3,11,0,7,0,9,0,5,10,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step204771 : Forces 13 101 12 [1,3,0,11,7,0,9,0,5,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step204772 : Forces 13 101 12 [1,3,0,0,7,11,9,0,5,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step204773 : Forces 13 101 12 [1,3,0,0,7,0,9,11,5,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step129861 : Forces 13 101 11 [1,3,0,0,7,0,9,0,5,10,6,2] [] Required := by
  refine splitGap ?_ step204769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204770⟩, step204771⟩, True.intro⟩, step204772⟩, True.intro⟩, step204773⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71618 : Forces 13 101 10 [1,3,0,0,7,0,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step129856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129857⟩, step129858⟩, True.intro⟩, step129859⟩, True.intro⟩, step129860⟩, True.intro⟩, step129861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129862 : Forces 13 101 11 [1,3,0,0,7,0,0,9,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step129863 : Forces 13 101 11 [1,3,10,0,7,0,0,9,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step204774 : Forces 13 101 12 [1,3,0,10,7,0,0,9,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step204775 : Forces 13 101 12 [1,3,11,10,7,0,0,9,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step295851 : Forces 13 101 13 [1,3,0,10,7,11,0,9,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step373216 : Forces 13 101 14 [1,3,12,10,7,11,0,9,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step373217 : Forces 13 101 14 [1,3,12,10,7,11,13,9,5,0,6,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step373218 : Forces 13 101 14 [1,3,12,10,7,11,0,9,5,13,6,2] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step295852 : Forces 13 101 13 [1,3,12,10,7,11,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step373216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373217⟩, True.intro⟩, True.intro⟩, step373218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373219 : Forces 13 101 14 [1,3,0,10,7,11,12,9,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step373220 : Forces 13 101 14 [1,3,13,10,7,11,12,9,5,0,6,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step373221 : Forces 13 101 14 [1,3,0,10,7,11,12,9,5,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step295853 : Forces 13 101 13 [1,3,0,10,7,11,12,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step373219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373220⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295854 : Forces 13 101 13 [1,3,0,10,7,11,0,9,5,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step204776 : Forces 13 101 12 [1,3,0,10,7,11,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step295851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295852⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295853⟩, True.intro⟩, True.intro⟩, step295854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295855 : Forces 13 101 13 [1,3,0,10,7,0,11,9,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step295856 : Forces 13 101 13 [1,3,12,10,7,0,11,9,5,0,6,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step373222 : Forces 13 101 14 [1,3,0,10,7,12,11,9,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step373223 : Forces 13 101 14 [1,3,13,10,7,12,11,9,5,0,6,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step373224 : Forces 13 101 14 [1,3,0,10,7,12,11,9,5,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step295857 : Forces 13 101 13 [1,3,0,10,7,12,11,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step373222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373223⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295858 : Forces 13 101 13 [1,3,0,10,7,0,11,9,5,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step204777 : Forces 13 101 12 [1,3,0,10,7,0,11,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step295855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295856⟩, True.intro⟩, True.intro⟩, step295857⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204778 : Forces 13 101 12 [1,3,0,10,7,0,0,9,5,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step129864 : Forces 13 101 11 [1,3,0,10,7,0,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step204774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204775⟩, True.intro⟩, True.intro⟩, step204776⟩, step204777⟩, True.intro⟩, True.intro⟩, step204778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204779 : Forces 13 101 12 [1,3,0,0,7,10,0,9,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step204780 : Forces 13 101 12 [1,3,11,0,7,10,0,9,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step295859 : Forces 13 101 13 [1,3,0,11,7,10,0,9,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step373225 : Forces 13 101 14 [1,3,12,11,7,10,0,9,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step373226 : Forces 13 101 14 [1,3,12,11,7,10,13,9,5,0,6,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step373227 : Forces 13 101 14 [1,3,12,11,7,10,0,9,5,13,6,2] [] Required := by
  refine collision 1 4 8 12 26 ?_
  decide +kernel

theorem step295860 : Forces 13 101 13 [1,3,12,11,7,10,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step373225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373226⟩, True.intro⟩, True.intro⟩, step373227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373228 : Forces 13 101 14 [1,3,0,11,7,10,12,9,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step373229 : Forces 13 101 14 [1,3,13,11,7,10,12,9,5,0,6,2] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step373230 : Forces 13 101 14 [1,3,0,11,7,10,12,9,5,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step295861 : Forces 13 101 13 [1,3,0,11,7,10,12,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step373228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373229⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295862 : Forces 13 101 13 [1,3,0,11,7,10,0,9,5,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step204781 : Forces 13 101 12 [1,3,0,11,7,10,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step295859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295860⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295861⟩, True.intro⟩, True.intro⟩, step295862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295863 : Forces 13 101 13 [1,3,0,0,7,10,11,9,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step373231 : Forces 13 101 14 [1,3,12,0,7,10,11,9,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step373232 : Forces 13 101 14 [1,3,12,13,7,10,11,9,5,0,6,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step373233 : Forces 13 101 14 [1,3,12,0,7,10,11,9,5,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step295864 : Forces 13 101 13 [1,3,12,0,7,10,11,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step373231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373232⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373234 : Forces 13 101 14 [1,3,0,12,7,10,11,9,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step373235 : Forces 13 101 14 [1,3,13,12,7,10,11,9,5,0,6,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step373236 : Forces 13 101 14 [1,3,0,12,7,10,11,9,5,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step295865 : Forces 13 101 13 [1,3,0,12,7,10,11,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step373234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373235⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295866 : Forces 13 101 13 [1,3,0,0,7,10,11,9,5,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step204782 : Forces 13 101 12 [1,3,0,0,7,10,11,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step295863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295864⟩, step295865⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204783 : Forces 13 101 12 [1,3,0,0,7,10,0,9,5,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step129865 : Forces 13 101 11 [1,3,0,0,7,10,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step204779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204780⟩, step204781⟩, True.intro⟩, True.intro⟩, step204782⟩, True.intro⟩, True.intro⟩, step204783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204784 : Forces 13 101 12 [1,3,0,0,7,0,10,9,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step204785 : Forces 13 101 12 [1,3,11,0,7,0,10,9,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step295867 : Forces 13 101 13 [1,3,0,11,7,0,10,9,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step373237 : Forces 13 101 14 [1,3,12,11,7,0,10,9,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step373238 : Forces 13 101 14 [1,3,12,11,7,13,10,9,5,0,6,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step373239 : Forces 13 101 14 [1,3,12,11,7,0,10,9,5,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step295868 : Forces 13 101 13 [1,3,12,11,7,0,10,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step373237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373238⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295869 : Forces 13 101 13 [1,3,0,11,7,12,10,9,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step295870 : Forces 13 101 13 [1,3,0,11,7,0,10,9,5,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step204786 : Forces 13 101 12 [1,3,0,11,7,0,10,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step295867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295868⟩, True.intro⟩, True.intro⟩, step295869⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295871 : Forces 13 101 13 [1,3,0,0,7,11,10,9,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step373240 : Forces 13 101 14 [1,3,12,0,7,11,10,9,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step373241 : Forces 13 101 14 [1,3,12,13,7,11,10,9,5,0,6,2] [] Required := by
  refine collision 1 5 5 9 35 ?_
  decide +kernel

theorem step373242 : Forces 13 101 14 [1,3,12,0,7,11,10,9,5,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step295872 : Forces 13 101 13 [1,3,12,0,7,11,10,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step373240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295873 : Forces 13 101 13 [1,3,0,12,7,11,10,9,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step295874 : Forces 13 101 13 [1,3,0,0,7,11,10,9,5,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step204787 : Forces 13 101 12 [1,3,0,0,7,11,10,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step295871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295872⟩, step295873⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204788 : Forces 13 101 12 [1,3,0,0,7,0,10,9,5,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step129866 : Forces 13 101 11 [1,3,0,0,7,0,10,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step204784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204785⟩, step204786⟩, True.intro⟩, step204787⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129867 : Forces 13 101 11 [1,3,0,0,7,0,0,9,5,10,6,2] [] Required := by
  refine priced 3 [(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step71619 : Forces 13 101 10 [1,3,0,0,7,0,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step129862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129863⟩, step129864⟩, True.intro⟩, step129865⟩, step129866⟩, True.intro⟩, True.intro⟩, step129867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71620 : Forces 13 101 10 [1,3,0,0,7,0,0,0,5,9,6,2] [] Required := by
  refine priced 3 [(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step33336 : Forces 13 101 9 [1,3,0,0,7,0,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step71614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71615⟩, step71616⟩, True.intro⟩, step71617⟩, step71618⟩, step71619⟩, True.intro⟩, step71620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14694 : Forces 13 101 8 [1,3,0,0,7,0,0,0,5,0,6,2] [] Required := by
  refine advance 10 12 ?_ step33336
  decide +kernel

theorem step71621 : Forces 13 101 10 [1,3,0,0,0,7,0,0,5,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
