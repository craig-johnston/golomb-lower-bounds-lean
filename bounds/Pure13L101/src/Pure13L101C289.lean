import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5015 : Forces 13 101 7 [1,0,0,0,2,0,0,4,0,0,5,3] [6] Required := by
  refine priced 18 [(1,p 0xcb262504d320c51e5962882),(1,p 0xcb24a504d11cc51a4922082),(1,p 0xca64a5044f18c51638e1882)] ?_
  decide +kernel

theorem step57197 : Forces 13 101 10 [1,6,0,0,2,0,0,4,0,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step109331 : Forces 13 101 11 [1,6,9,0,2,0,0,4,0,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step109332 : Forces 13 101 11 [1,6,9,10,2,0,0,4,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step176033 : Forces 13 101 12 [1,6,9,0,2,10,0,4,0,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step176034 : Forces 13 101 12 [1,6,9,11,2,10,0,4,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step176035 : Forces 13 101 12 [1,6,9,0,2,10,11,4,0,0,5,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step176036 : Forces 13 101 12 [1,6,9,0,2,10,0,4,11,0,5,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step176037 : Forces 13 101 12 [1,6,9,0,2,10,0,4,0,11,5,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step109333 : Forces 13 101 11 [1,6,9,0,2,10,0,4,0,0,5,3] [] Required := by
  refine splitGap ?_ step176033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176034⟩, True.intro⟩, True.intro⟩, step176035⟩, True.intro⟩, step176036⟩, step176037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176038 : Forces 13 101 12 [1,6,9,0,2,0,10,4,0,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step176039 : Forces 13 101 12 [1,6,9,11,2,0,10,4,0,0,5,3] [] Required := by
  refine priced 10000 [(294,p 0x32c98940a49c99262873103186),(294,p 0x1964b4a04a4e4483143988),(294,p 0x1964b4a04a4e4483143188),(589,p 0x65525281e398a)] ?_
  decide +kernel

theorem step263942 : Forces 13 101 13 [1,6,9,0,2,11,10,4,0,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step263943 : Forces 13 101 13 [1,6,9,12,2,11,10,4,0,0,5,3] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step263944 : Forces 13 101 13 [1,6,9,0,2,11,10,4,12,0,5,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step263945 : Forces 13 101 13 [1,6,9,0,2,11,10,4,0,12,5,3] [] Required := by
  refine priced 2 [(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step176040 : Forces 13 101 12 [1,6,9,0,2,11,10,4,0,0,5,3] [] Required := by
  refine splitGap ?_ step263942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263943⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263944⟩, step263945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176041 : Forces 13 101 12 [1,6,9,0,2,0,10,4,11,0,5,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step176042 : Forces 13 101 12 [1,6,9,0,2,0,10,4,0,11,5,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step109334 : Forces 13 101 11 [1,6,9,0,2,0,10,4,0,0,5,3] [] Required := by
  refine splitGap ?_ step176038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176039⟩, True.intro⟩, step176040⟩, True.intro⟩, True.intro⟩, step176041⟩, step176042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109335 : Forces 13 101 11 [1,6,9,0,2,0,0,4,10,0,5,3] [] Required := by
  refine priced 10003 [(526,p 0x19314918a4154c931468c41852082902),(527,p 0x19314918a4134c931468a41852082902)] ?_
  decide +kernel

theorem step109336 : Forces 13 101 11 [1,6,9,0,2,0,0,4,0,10,5,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step57198 : Forces 13 101 10 [1,6,9,0,2,0,0,4,0,0,5,3] [] Required := by
  refine splitGap ?_ step109331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109332⟩, True.intro⟩, step109333⟩, step109334⟩, True.intro⟩, step109335⟩, step109336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57199 : Forces 13 101 10 [1,6,0,9,2,0,0,4,0,0,5,3] [] Required := by
  refine priced 9 [(1,p 0x32c98941344831441882c518828c2)] ?_
  decide +kernel

theorem step109337 : Forces 13 101 11 [1,6,0,0,2,9,0,4,0,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step263946 : Forces 13 101 13 [1,6,10,0,2,9,0,4,0,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step263947 : Forces 13 101 13 [1,6,10,12,2,9,0,4,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step263948 : Forces 13 101 13 [1,6,10,0,2,9,12,4,0,0,5,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step263949 : Forces 13 101 13 [1,6,10,0,2,9,0,4,12,0,5,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step263950 : Forces 13 101 13 [1,6,10,0,2,9,0,4,0,12,5,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step176043 : Forces 13 101 12 [1,6,10,0,2,9,0,4,0,0,5,3] [] Required := by
  refine splitGap ?_ step263946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263947⟩, True.intro⟩, True.intro⟩, step263948⟩, True.intro⟩, step263949⟩, step263950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109338 : Forces 13 101 11 [1,6,10,0,2,9,0,4,0,0,5,3] [] Required := by
  refine advance 4 6 ?_ step176043
  decide +kernel

theorem step109339 : Forces 13 101 11 [1,6,0,10,2,9,0,4,0,0,5,3] [] Required := by
  refine priced 10 [(1,p 0x1964c4a0990730839441c834518828c2),(1,p 0x5494a439ce)] ?_
  decide +kernel

theorem step109340 : Forces 13 101 11 [1,6,0,0,2,9,10,4,0,0,5,3] [] Required := by
  refine priced 16 [(1,p 0x1964c4a0524e252612929134518828c2),(2,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step109341 : Forces 13 101 11 [1,6,0,0,2,9,0,4,10,0,5,3] [] Required := by
  refine priced 10003 [(526,p 0x19314918a41524e612728d34518828c2),(527,p 0x19314918a41324e612728d2c518828c2)] ?_
  decide +kernel

theorem step263951 : Forces 13 101 13 [1,6,0,0,2,9,0,4,0,10,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step263952 : Forces 13 101 13 [1,6,12,0,2,9,0,4,0,10,5,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step263953 : Forces 13 101 13 [1,6,0,12,2,9,0,4,0,10,5,3] [] Required := by
  refine priced 9997 [(625,p 0x64c4a0b92730939441c834618830c2),(208,p 0x64c4a0990730839441c834618830c2)] ?_
  decide +kernel

theorem step354056 : Forces 13 101 14 [1,6,0,0,2,9,12,4,0,10,5,3] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step354057 : Forces 13 101 14 [1,6,13,0,2,9,12,4,0,10,5,3] [] Required := by
  refine priced 2 [(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step354058 : Forces 13 101 14 [1,6,0,13,2,9,12,4,0,10,5,3] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step354059 : Forces 13 101 14 [1,6,0,0,2,9,12,4,13,10,5,3] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step263954 : Forces 13 101 13 [1,6,0,0,2,9,12,4,0,10,5,3] [] Required := by
  refine splitGap ?_ step354056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354057⟩, step354058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354060 : Forces 13 101 14 [1,6,0,0,2,9,0,4,12,10,5,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step406416 : Forces 13 101 15 [1,6,13,0,2,9,0,4,12,10,5,3] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step406417 : Forces 13 101 15 [1,6,13,14,2,9,0,4,12,10,5,3] [] Required := by
  refine collision 2 4 8 11 27 ?_
  decide +kernel

theorem step406418 : Forces 13 101 15 [1,6,13,0,2,9,14,4,12,10,5,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step354061 : Forces 13 101 14 [1,6,13,0,2,9,0,4,12,10,5,3] [] Required := by
  refine splitGap ?_ step406416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406417⟩, True.intro⟩, True.intro⟩, step406418⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354062 : Forces 13 101 14 [1,6,0,13,2,9,0,4,12,10,5,3] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step354063 : Forces 13 101 14 [1,6,0,0,2,9,13,4,12,10,5,3] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step263955 : Forces 13 101 13 [1,6,0,0,2,9,0,4,12,10,5,3] [] Required := by
  refine splitGap ?_ step354060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354061⟩, step354062⟩, True.intro⟩, True.intro⟩, step354063⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176044 : Forces 13 101 12 [1,6,0,0,2,9,0,4,0,10,5,3] [] Required := by
  refine splitGap ?_ step263951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263952⟩, step263953⟩, True.intro⟩, True.intro⟩, step263954⟩, True.intro⟩, step263955⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109342 : Forces 13 101 11 [1,6,0,0,2,9,0,4,0,10,5,3] [] Required := by
  refine advance 4 6 ?_ step176044
  decide +kernel

theorem step57200 : Forces 13 101 10 [1,6,0,0,2,9,0,4,0,0,5,3] [] Required := by
  refine splitGap ?_ step109337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109338⟩, step109339⟩, True.intro⟩, True.intro⟩, step109340⟩, True.intro⟩, step109341⟩, step109342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109343 : Forces 13 101 11 [1,6,0,0,2,0,9,4,0,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step176045 : Forces 13 101 12 [1,6,10,0,2,0,9,4,0,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step176046 : Forces 13 101 12 [1,6,10,11,2,0,9,4,0,0,5,3] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step176047 : Forces 13 101 12 [1,6,10,0,2,11,9,4,0,0,5,3] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step176048 : Forces 13 101 12 [1,6,10,0,2,0,9,4,11,0,5,3] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e4c931478c41852082902)] ?_
  decide +kernel

theorem step176049 : Forces 13 101 12 [1,6,10,0,2,0,9,4,0,11,5,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step109344 : Forces 13 101 11 [1,6,10,0,2,0,9,4,0,0,5,3] [] Required := by
  refine splitGap ?_ step176045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176046⟩, True.intro⟩, step176047⟩, True.intro⟩, True.intro⟩, step176048⟩, step176049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109345 : Forces 13 101 11 [1,6,0,10,2,0,9,4,0,0,5,3] [] Required := by
  refine priced 10 [(1,p 0x1964c4a0524e448314418834518828c2)] ?_
  decide +kernel

theorem step109346 : Forces 13 101 11 [1,6,0,0,2,10,9,4,0,0,5,3] [] Required := by
  refine priced 16 [(1,p 0x1964c4a0524e252612929134518828c2),(2,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step109347 : Forces 13 101 11 [1,6,0,0,2,0,9,4,10,0,5,3] [] Required := by
  refine priced 164 [(2,p 0x19314918a40c51c992629134518828c2),(10,p 0x19314918a40b51c992629134518828c2),(2,p 0x19314918a40b51c890628d2c518828c2),(1,p 0xc98a48b520890628b1c318818c2)] ?_
  decide +kernel

theorem step176050 : Forces 13 101 12 [1,6,0,0,2,0,9,4,0,10,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step176051 : Forces 13 101 12 [1,6,11,0,2,0,9,4,0,10,5,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step176052 : Forces 13 101 12 [1,6,0,11,2,0,9,4,0,10,5,3] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step176053 : Forces 13 101 12 [1,6,0,0,2,11,9,4,0,10,5,3] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step176054 : Forces 13 101 12 [1,6,0,0,2,0,9,4,11,10,5,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step109348 : Forces 13 101 11 [1,6,0,0,2,0,9,4,0,10,5,3] [] Required := by
  refine splitGap ?_ step176050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176051⟩, step176052⟩, True.intro⟩, step176053⟩, True.intro⟩, True.intro⟩, step176054⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57201 : Forces 13 101 10 [1,6,0,0,2,0,9,4,0,0,5,3] [] Required := by
  refine splitGap ?_ step109343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109344⟩, step109345⟩, True.intro⟩, step109346⟩, True.intro⟩, True.intro⟩, step109347⟩, step109348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57202 : Forces 13 101 10 [1,6,0,0,2,0,0,4,9,0,5,3] [] Required := by
  refine priced 10 [(1,p 0x32629231482a992628d34518828c2)] ?_
  decide +kernel

theorem step109349 : Forces 13 101 11 [1,6,0,0,2,0,0,4,0,9,5,3] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step109350 : Forces 13 101 11 [1,6,10,0,2,0,0,4,0,9,5,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step109351 : Forces 13 101 11 [1,6,0,10,2,0,0,4,0,9,5,3] [] Required := by
  refine priced 10 [(1,p 0xc989415448314418834518828c2)] ?_
  decide +kernel

theorem step176055 : Forces 13 101 12 [1,6,0,0,2,10,0,4,0,9,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step176056 : Forces 13 101 12 [1,6,11,0,2,10,0,4,0,9,5,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step176057 : Forces 13 101 12 [1,6,0,11,2,10,0,4,0,9,5,3] [] Required := by
  refine priced 10000 [(455,p 0x64c4a0a92730839441c834618830c2),(454,p 0x64c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step354064 : Forces 13 101 14 [1,6,0,0,2,10,11,4,0,9,5,3] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step354065 : Forces 13 101 14 [1,6,13,0,2,10,11,4,0,9,5,3] [] Required := by
  refine priced 5 [(1,p 0x5494a03108),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step354066 : Forces 13 101 14 [1,6,0,13,2,10,11,4,0,9,5,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step354067 : Forces 13 101 14 [1,6,0,0,2,10,11,4,13,9,5,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step263956 : Forces 13 101 13 [1,6,0,0,2,10,11,4,0,9,5,3] [] Required := by
  refine splitGap ?_ step354064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354065⟩, step354066⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354067⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176058 : Forces 13 101 12 [1,6,0,0,2,10,11,4,0,9,5,3] [] Required := by
  refine advance 4 6 ?_ step263956
  decide +kernel

theorem step176059 : Forces 13 101 12 [1,6,0,0,2,10,0,4,11,9,5,3] [] Required := by
  refine priced 10003 [(571,p 0x1320e610728d34518828c2),(858,p 0x1320e610728d2c318818c2)] ?_
  decide +kernel

theorem step109352 : Forces 13 101 11 [1,6,0,0,2,10,0,4,0,9,5,3] [] Required := by
  refine splitGap ?_ step176055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176056⟩, step176057⟩, True.intro⟩, True.intro⟩, step176058⟩, True.intro⟩, step176059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109353 : Forces 13 101 11 [1,6,0,0,2,0,10,4,0,9,5,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step109354 : Forces 13 101 11 [1,6,0,0,2,0,0,4,10,9,5,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step57203 : Forces 13 101 10 [1,6,0,0,2,0,0,4,0,9,5,3] [] Required := by
  refine splitGap ?_ step109349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109350⟩, step109351⟩, True.intro⟩, step109352⟩, step109353⟩, True.intro⟩, step109354⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26050 : Forces 13 101 9 [1,6,0,0,2,0,0,4,0,0,5,3] [] Required := by
  refine splitGap ?_ step57197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57198⟩, step57199⟩, True.intro⟩, step57200⟩, step57201⟩, True.intro⟩, step57202⟩, step57203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11831 : Forces 13 101 8 [1,6,0,0,2,0,0,4,0,0,5,3] [] Required := by
  refine advance 10 12 ?_ step26050
  decide +kernel

theorem step5016 : Forces 13 101 7 [1,6,0,0,2,0,0,4,0,0,5,3] [] Required := by
  refine advance 0 2 ?_ step11831
  decide +kernel

theorem step11832 : Forces 13 101 8 [1,0,6,0,2,0,0,4,0,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step11833 : Forces 13 101 8 [1,7,6,0,2,0,0,4,0,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step11834 : Forces 13 101 8 [1,0,6,7,2,0,0,4,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a09a6418a1cc4162882),(1,p 0x196494a09a2398a18c4122082),(1,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step11835 : Forces 13 101 8 [1,0,6,0,2,7,0,4,0,0,5,3] [] Required := by
  refine priced 9998 [(98,p 0x32c98941524e61272911c831a3082),(686,p 0x32c98941524e612728f1883162882),(196,p 0x32a92941120e610728d14830e1882),(1373,p 0x294a0a1082)] ?_
  decide +kernel

theorem step57204 : Forces 13 101 10 [1,0,6,0,2,0,7,4,0,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step263957 : Forces 13 101 13 [1,9,6,0,2,0,7,4,0,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step263958 : Forces 13 101 13 [1,9,6,12,2,0,7,4,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step263959 : Forces 13 101 13 [1,9,6,0,2,12,7,4,0,0,5,3] [] Required := by
  refine priced 9999 [(370,p 0xcb26250252712930949488e41862083102),(2223,p 0x194c94a02908)] ?_
  decide +kernel

theorem step263960 : Forces 13 101 13 [1,9,6,0,2,0,7,4,12,0,5,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step354068 : Forces 13 101 14 [1,9,6,0,2,0,7,4,0,12,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step354069 : Forces 13 101 14 [1,9,6,13,2,0,7,4,0,12,5,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step354070 : Forces 13 101 14 [1,9,6,0,2,13,7,4,0,12,5,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step354071 : Forces 13 101 14 [1,9,6,0,2,0,7,4,13,12,5,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step263961 : Forces 13 101 13 [1,9,6,0,2,0,7,4,0,12,5,3] [] Required := by
  refine splitGap ?_ step354068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354069⟩, True.intro⟩, step354070⟩, True.intro⟩, True.intro⟩, step354071⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176060 : Forces 13 101 12 [1,9,6,0,2,0,7,4,0,0,5,3] [] Required := by
  refine splitGap ?_ step263957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263958⟩, True.intro⟩, step263959⟩, True.intro⟩, True.intro⟩, step263960⟩, step263961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109355 : Forces 13 101 11 [1,9,6,0,2,0,7,4,0,0,5,3] [] Required := by
  refine advance 6 8 ?_ step176060
  decide +kernel

theorem step57205 : Forces 13 101 10 [1,9,6,0,2,0,7,4,0,0,5,3] [] Required := by
  refine advance 0 2 ?_ step109355
  decide +kernel

theorem step57206 : Forces 13 101 10 [1,0,6,9,2,0,7,4,0,0,5,3] [] Required := by
  refine collision 3 5 6 8 11 ?_
  decide +kernel

theorem step57207 : Forces 13 101 10 [1,0,6,0,2,9,7,4,0,0,5,3] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step57208 : Forces 13 101 10 [1,0,6,0,2,0,7,4,9,0,5,3] [] Required := by
  refine priced 10005 [(312,p 0x19314918a40b51c992628f1c83162882),(313,p 0x19314918a40b51c992628d1883162882),(313,p 0x19314918a40a51c992628d1883162882)] ?_
  decide +kernel

theorem step109356 : Forces 13 101 11 [1,0,6,0,2,0,7,4,0,9,5,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step109357 : Forces 13 101 11 [1,10,6,0,2,0,7,4,0,9,5,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step109358 : Forces 13 101 11 [1,0,6,10,2,0,7,4,0,9,5,3] [] Required := by
  refine priced 10000 [(48,p 0x64c4a05a4e549314418820c31a3082),(104,p 0x64c4a05a4e54931439881cc31a3082),(48,p 0x64c4a05a4e54831439881cc31a3082),(19,p 0x64c4a05a4e44831439881cc3162882),(200,p 0x64c4a05a4e448314318818c3162882),(200,p 0x64c4a0524e448314318818c3162882),(19,p 0x64b4a0524e448314318818c3162882),(19,p 0x192d2822398a18c4162882),(57,p 0xc9694111cc5122082),(38,p 0xc9494111cc5122082),(19,p 0xa94941118c5122082),(915,p 0x14948f18c50e1882)] ?_
  decide +kernel

theorem step109359 : Forces 13 101 11 [1,0,6,0,2,10,7,4,0,9,5,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step109360 : Forces 13 101 11 [1,0,6,0,2,0,7,4,10,9,5,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step57209 : Forces 13 101 10 [1,0,6,0,2,0,7,4,0,9,5,3] [] Required := by
  refine splitGap ?_ step109356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step109357⟩, True.intro⟩, step109358⟩, True.intro⟩, step109359⟩, True.intro⟩, True.intro⟩, step109360⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26051 : Forces 13 101 9 [1,0,6,0,2,0,7,4,0,0,5,3] [] Required := by
  refine splitGap ?_ step57204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step57205⟩, True.intro⟩, step57206⟩, True.intro⟩, step57207⟩, True.intro⟩, True.intro⟩, step57208⟩, step57209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11836 : Forces 13 101 8 [1,0,6,0,2,0,7,4,0,0,5,3] [] Required := by
  refine advance 10 12 ?_ step26051
  decide +kernel

theorem step11837 : Forces 13 101 8 [1,0,6,0,2,0,0,4,7,0,5,3] [] Required := by
  refine priced 10 [(1,p 0x32629231482a992628d1883162882)] ?_
  decide +kernel

theorem step57210 : Forces 13 101 10 [1,0,6,0,2,0,0,4,0,7,5,3] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step57211 : Forces 13 101 10 [1,9,6,0,2,0,0,4,0,7,5,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step57212 : Forces 13 101 10 [1,0,6,9,2,0,0,4,0,7,5,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step57213 : Forces 13 101 10 [1,0,6,0,2,9,0,4,0,7,5,3] [] Required := by
  refine priced 50 [(2,p 0xc98941320e610728d1883162882),(2,p 0xc94941120e610728d14830e1882),(4,p 0xb94941120e610728d14830e1882),(5,p 0xa1082)] ?_
  decide +kernel

theorem step109361 : Forces 13 101 11 [1,0,6,0,2,0,9,4,0,7,5,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step109362 : Forces 13 101 11 [1,10,6,0,2,0,9,4,0,7,5,3] [] Required := by
  refine priced 9998 [(833,p 0x64c4a0524e44831468c41852082902),(834,p 0x4a523463142908),(833,p 0x25291a318a)] ?_
  decide +kernel

theorem step109363 : Forces 13 101 11 [1,0,6,10,2,0,9,4,0,7,5,3] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step109364 : Forces 13 101 11 [1,0,6,0,2,10,9,4,0,7,5,3] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step109365 : Forces 13 101 11 [1,0,6,0,2,0,9,4,10,7,5,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step57214 : Forces 13 101 10 [1,0,6,0,2,0,9,4,0,7,5,3] [] Required := by
  refine splitGap ?_ step109361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step109362⟩, True.intro⟩, step109363⟩, True.intro⟩, step109364⟩, True.intro⟩, True.intro⟩, step109365⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57215 : Forces 13 101 10 [1,0,6,0,2,0,0,4,9,7,5,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step26052 : Forces 13 101 9 [1,0,6,0,2,0,0,4,0,7,5,3] [] Required := by
  refine splitGap ?_ step57210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step57211⟩, True.intro⟩, step57212⟩, True.intro⟩, step57213⟩, step57214⟩, True.intro⟩, step57215⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11838 : Forces 13 101 8 [1,0,6,0,2,0,0,4,0,7,5,3] [] Required := by
  refine advance 10 12 ?_ step26052
  decide +kernel

theorem step5017 : Forces 13 101 7 [1,0,6,0,2,0,0,4,0,0,5,3] [] Required := by
  refine splitGap ?_ step11832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11833⟩, True.intro⟩, step11834⟩, True.intro⟩, step11835⟩, step11836⟩, True.intro⟩, step11837⟩, step11838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5018 : Forces 13 101 7 [1,0,0,6,2,0,0,4,0,0,5,3] [] Required := by
  refine collision 3 5 10 12 8 ?_
  decide +kernel

theorem step5019 : Forces 13 101 7 [1,0,0,0,2,6,0,4,0,0,5,3] [] Required := by
  refine collision 4 6 10 12 8 ?_
  decide +kernel

theorem step11839 : Forces 13 101 8 [1,0,0,0,2,0,6,4,0,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x659312812939320c51e5962882),(1,p 0x65925281293911cc51a4922082),(1,p 0x32992940f18c51638e1882)] ?_
  decide +kernel

theorem step11840 : Forces 13 101 8 [1,7,0,0,2,0,6,4,0,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step11841 : Forces 13 101 8 [1,0,7,0,2,0,6,4,0,0,5,3] [] Required := by
  refine priced 10000 [(678,p 0x32c98940c49c99262911c83162882),(85,p 0x32a92940949c890628f1483162882),(84,p 0x194c94a0890628b14830e1882),(1272,p 0x294a0a1082),(508,p 0xa1082)] ?_
  decide +kernel

theorem step11842 : Forces 13 101 8 [1,0,0,7,2,0,6,4,0,0,5,3] [] Required := by
  refine priced 10003 [(526,p 0x32c98940a49c99062883106962882),(527,p 0x32c96940949c89062873105962882)] ?_
  decide +kernel

theorem step11843 : Forces 13 101 8 [1,0,0,0,2,7,6,4,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25261e5962882),(1,p 0xcb24a5025271a4922082),(1,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step11844 : Forces 13 101 8 [1,0,0,0,2,0,6,4,7,0,5,3] [] Required := by
  refine priced 9999 [(667,p 0x326292314818a39324c5227962882),(166,p 0x326292314818a39324c5165962882),(1167,p 0x38a1082)] ?_
  decide +kernel

theorem step11845 : Forces 13 101 8 [1,0,0,0,2,0,6,4,0,7,5,3] [] Required := by
  refine priced 9998 [(714,p 0x19312818939324c5227962882),(238,p 0xf18c51638a1082),(1905,p 0x38a1082)] ?_
  decide +kernel

theorem step5020 : Forces 13 101 7 [1,0,0,0,2,0,6,4,0,0,5,3] [] Required := by
  refine splitGap ?_ step11839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11840⟩, step11841⟩, step11842⟩, True.intro⟩, step11843⟩, True.intro⟩, True.intro⟩, step11844⟩, step11845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5021 : Forces 13 101 7 [1,0,0,0,2,0,0,4,6,0,5,3] [] Required := by
  refine priced 20 [(1,p 0x64c52462905d324c51e6962882),(1,p 0x64c52462904d320c51a5962882)] ?_
  decide +kernel

theorem step11846 : Forces 13 101 8 [1,0,0,0,2,0,0,4,0,6,5,3] [7] Required := by
  refine priced 18 [(1,p 0x3262504d320c51e5962882),(1,p 0x324a504d11cc51a4922082),(1,p 0x264a5044f18c51638e1882)] ?_
  decide +kernel

theorem step11847 : Forces 13 101 8 [1,7,0,0,2,0,0,4,0,6,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step11848 : Forces 13 101 8 [1,0,7,0,2,0,0,4,0,6,5,3] [] Required := by
  refine priced 10 [(1,p 0x1931282a890628d1883162882),(1,p 0x44d18c50a1082)] ?_
  decide +kernel

theorem step11849 : Forces 13 101 8 [1,0,0,7,2,0,0,4,0,6,5,3] [] Required := by
  refine priced 10 [(1,p 0x1931282a89062883106962882)] ?_
  decide +kernel

theorem step11850 : Forces 13 101 8 [1,0,0,0,2,7,0,4,0,6,5,3] [] Required := by
  refine priced 9999 [(333,p 0x1931282641cc20e51a6962882),(389,p 0x1931282241cc20e51a58e1882),(611,p 0x1729282241cc20e51a58e1882),(834,p 0x4a5220e71638a1082),(833,p 0x38a1082)] ?_
  decide +kernel

theorem step11851 : Forces 13 101 8 [1,0,0,0,2,0,7,4,0,6,5,3] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step11852 : Forces 13 101 8 [1,0,0,0,2,0,0,4,7,6,5,3] [] Required := by
  refine collision 7 9 9 11 11 ?_
  decide +kernel

theorem step5022 : Forces 13 101 7 [1,0,0,0,2,0,0,4,0,6,5,3] [] Required := by
  refine splitGap ?_ step11846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11847⟩, step11848⟩, step11849⟩, True.intro⟩, step11850⟩, step11851⟩, True.intro⟩, step11852⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1840 : Forces 13 101 6 [1,0,0,0,2,0,0,4,0,0,5,3] [] Required := by
  refine splitGap ?_ step5015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5016⟩, step5017⟩, step5018⟩, True.intro⟩, step5019⟩, step5020⟩, True.intro⟩, step5021⟩, step5022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1841 : Forces 13 101 6 [1,0,0,0,2,0,0,0,4,0,0,3] [5] Required := by
  refine priced 18 [(1,p 0x32c98a4994d320c51e5962882),(1,p 0x32c98a4934d11cc51a4922082),(1,p 0xc98a51344f18c51638e1882)] ?_
  decide +kernel

end Pure13L101
