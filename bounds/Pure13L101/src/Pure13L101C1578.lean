import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step149427 : Forces 13 101 11 [1,6,0,0,4,8,0,0,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step227895 : Forces 13 101 12 [1,6,10,0,4,8,0,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step227896 : Forces 13 101 12 [1,6,10,11,4,8,0,0,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step389086 : Forces 13 101 14 [1,6,10,0,4,8,11,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step389087 : Forces 13 101 14 [1,6,10,13,4,8,11,0,9,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step425411 : Forces 13 101 15 [1,6,10,0,4,8,11,13,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step425412 : Forces 13 101 15 [1,6,10,14,4,8,11,13,9,0,3,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step425413 : Forces 13 101 15 [1,6,10,0,4,8,11,13,9,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step389088 : Forces 13 101 14 [1,6,10,0,4,8,11,13,9,0,3,2] [] Required := by
  refine splitGap ?_ step425411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425412⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389089 : Forces 13 101 14 [1,6,10,0,4,8,11,0,9,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step321215 : Forces 13 101 13 [1,6,10,0,4,8,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step389086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389087⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389088⟩, True.intro⟩, step389089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227897 : Forces 13 101 12 [1,6,10,0,4,8,11,0,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step321215
  decide +kernel

theorem step389090 : Forces 13 101 14 [1,6,10,0,4,8,0,11,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step389091 : Forces 13 101 14 [1,6,10,13,4,8,0,11,9,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step425414 : Forces 13 101 15 [1,6,10,0,4,8,13,11,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step425415 : Forces 13 101 15 [1,6,10,14,4,8,13,11,9,0,3,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step425416 : Forces 13 101 15 [1,6,10,0,4,8,13,11,9,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step389092 : Forces 13 101 14 [1,6,10,0,4,8,13,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step425414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425415⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389093 : Forces 13 101 14 [1,6,10,0,4,8,0,11,9,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step321216 : Forces 13 101 13 [1,6,10,0,4,8,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step389090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389091⟩, True.intro⟩, True.intro⟩, step389092⟩, True.intro⟩, True.intro⟩, step389093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227898 : Forces 13 101 12 [1,6,10,0,4,8,0,11,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step321216
  decide +kernel

theorem step227899 : Forces 13 101 12 [1,6,10,0,4,8,0,0,9,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step149428 : Forces 13 101 11 [1,6,10,0,4,8,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step227895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step227896⟩, True.intro⟩, True.intro⟩, step227897⟩, step227898⟩, True.intro⟩, step227899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227900 : Forces 13 101 12 [1,6,0,10,4,8,0,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step227901 : Forces 13 101 12 [1,6,11,10,4,8,0,0,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step389094 : Forces 13 101 14 [1,6,0,10,4,8,11,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step389095 : Forces 13 101 14 [1,6,13,10,4,8,11,0,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step389096 : Forces 13 101 14 [1,6,0,10,4,8,11,13,9,0,3,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step389097 : Forces 13 101 14 [1,6,0,10,4,8,11,0,9,13,3,2] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step321217 : Forces 13 101 13 [1,6,0,10,4,8,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step389094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389095⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389096⟩, True.intro⟩, step389097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227902 : Forces 13 101 12 [1,6,0,10,4,8,11,0,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step321217
  decide +kernel

theorem step389098 : Forces 13 101 14 [1,6,0,10,4,8,0,11,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step389099 : Forces 13 101 14 [1,6,13,10,4,8,0,11,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step441927 : Forces 13 101 16 [1,6,0,10,4,8,13,11,9,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step441928 : Forces 13 101 16 [1,6,15,10,4,8,13,11,9,0,3,2] [] Required := by
  refine collision 0 4 5 8 32 ?_
  decide +kernel

theorem step441929 : Forces 13 101 16 [1,6,0,10,4,8,13,11,9,15,3,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step425417 : Forces 13 101 15 [1,6,0,10,4,8,13,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step441927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441928⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389100 : Forces 13 101 14 [1,6,0,10,4,8,13,11,9,0,3,2] [] Required := by
  refine advance 3 5 ?_ step425417
  decide +kernel

theorem step389101 : Forces 13 101 14 [1,6,0,10,4,8,0,11,9,13,3,2] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step321218 : Forces 13 101 13 [1,6,0,10,4,8,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step389098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389099⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389100⟩, True.intro⟩, True.intro⟩, step389101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227903 : Forces 13 101 12 [1,6,0,10,4,8,0,11,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step321218
  decide +kernel

theorem step227904 : Forces 13 101 12 [1,6,0,10,4,8,0,0,9,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step149429 : Forces 13 101 11 [1,6,0,10,4,8,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step227900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227901⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227902⟩, step227903⟩, True.intro⟩, step227904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227905 : Forces 13 101 12 [1,6,0,0,4,8,10,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step227906 : Forces 13 101 12 [1,6,11,0,4,8,10,0,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step389102 : Forces 13 101 14 [1,6,0,11,4,8,10,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step389103 : Forces 13 101 14 [1,6,13,11,4,8,10,0,9,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x64c5249928388418420a)] ?_
  decide +kernel

theorem step389104 : Forces 13 101 14 [1,6,0,11,4,8,10,13,9,0,3,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step389105 : Forces 13 101 14 [1,6,0,11,4,8,10,0,9,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step321219 : Forces 13 101 13 [1,6,0,11,4,8,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step389102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389103⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389104⟩, True.intro⟩, step389105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227907 : Forces 13 101 12 [1,6,0,11,4,8,10,0,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step321219
  decide +kernel

theorem step389106 : Forces 13 101 14 [1,6,0,0,4,8,10,11,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step389107 : Forces 13 101 14 [1,6,13,0,4,8,10,11,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step425418 : Forces 13 101 15 [1,6,0,13,4,8,10,11,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425419 : Forces 13 101 15 [1,6,14,13,4,8,10,11,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step425420 : Forces 13 101 15 [1,6,0,13,4,8,10,11,9,14,3,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step389108 : Forces 13 101 14 [1,6,0,13,4,8,10,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step425418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425419⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389109 : Forces 13 101 14 [1,6,0,0,4,8,10,11,9,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step321220 : Forces 13 101 13 [1,6,0,0,4,8,10,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step389106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389107⟩, step389108⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227908 : Forces 13 101 12 [1,6,0,0,4,8,10,11,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step321220
  decide +kernel

theorem step227909 : Forces 13 101 12 [1,6,0,0,4,8,10,0,9,11,3,2] [] Required := by
  refine priced 3 [(1,p 0x990838d1c318818c2)] ?_
  decide +kernel

theorem step149430 : Forces 13 101 11 [1,6,0,0,4,8,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step227905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227906⟩, step227907⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227908⟩, True.intro⟩, step227909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227910 : Forces 13 101 12 [1,6,0,0,4,8,0,10,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step389110 : Forces 13 101 14 [1,6,11,0,4,8,0,10,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step389111 : Forces 13 101 14 [1,6,11,13,4,8,0,10,9,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step425421 : Forces 13 101 15 [1,6,11,0,4,8,13,10,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step425422 : Forces 13 101 15 [1,6,11,14,4,8,13,10,9,0,3,2] [] Required := by
  refine collision 0 4 6 9 32 ?_
  decide +kernel

theorem step425423 : Forces 13 101 15 [1,6,11,0,4,8,13,10,9,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step389112 : Forces 13 101 14 [1,6,11,0,4,8,13,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step425421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425422⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389113 : Forces 13 101 14 [1,6,11,0,4,8,0,10,9,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step321221 : Forces 13 101 13 [1,6,11,0,4,8,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step389110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389111⟩, True.intro⟩, True.intro⟩, step389112⟩, True.intro⟩, True.intro⟩, step389113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227911 : Forces 13 101 12 [1,6,11,0,4,8,0,10,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step321221
  decide +kernel

theorem step389114 : Forces 13 101 14 [1,6,0,11,4,8,0,10,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step389115 : Forces 13 101 14 [1,6,13,11,4,8,0,10,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step389116 : Forces 13 101 14 [1,6,0,11,4,8,13,10,9,0,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step425424 : Forces 13 101 15 [1,6,0,11,4,8,0,10,9,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step425425 : Forces 13 101 15 [1,6,14,11,4,8,0,10,9,13,3,2] [] Required := by
  refine collision 2 4 8 11 25 ?_
  decide +kernel

theorem step425426 : Forces 13 101 15 [1,6,0,11,4,8,14,10,9,13,3,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step389117 : Forces 13 101 14 [1,6,0,11,4,8,0,10,9,13,3,2] [] Required := by
  refine splitGap ?_ step425424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425425⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425426⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321222 : Forces 13 101 13 [1,6,0,11,4,8,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step389114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389115⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389116⟩, True.intro⟩, True.intro⟩, step389117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227912 : Forces 13 101 12 [1,6,0,11,4,8,0,10,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step321222
  decide +kernel

theorem step227913 : Forces 13 101 12 [1,6,0,0,4,8,11,10,9,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step389118 : Forces 13 101 14 [1,6,0,0,4,8,0,10,9,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step389119 : Forces 13 101 14 [1,6,13,0,4,8,0,10,9,11,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step389120 : Forces 13 101 14 [1,6,0,13,4,8,0,10,9,11,3,2] [] Required := by
  refine collision 3 6 8 12 25 ?_
  decide +kernel

theorem step389121 : Forces 13 101 14 [1,6,0,0,4,8,13,10,9,11,3,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step321223 : Forces 13 101 13 [1,6,0,0,4,8,0,10,9,11,3,2] [] Required := by
  refine splitGap ?_ step389118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389119⟩, step389120⟩, True.intro⟩, True.intro⟩, step389121⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227914 : Forces 13 101 12 [1,6,0,0,4,8,0,10,9,11,3,2] [] Required := by
  refine advance 4 6 ?_ step321223
  decide +kernel

theorem step149431 : Forces 13 101 11 [1,6,0,0,4,8,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step227910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227911⟩, step227912⟩, True.intro⟩, True.intro⟩, step227913⟩, True.intro⟩, True.intro⟩, step227914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149432 : Forces 13 101 11 [1,6,0,0,4,8,0,0,9,10,3,2] [] Required := by
  refine priced 10000 [(1667,p 0x4d11ce60e728d1c318818c2),(1666,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step87499 : Forces 13 101 10 [1,6,0,0,4,8,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step149427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149428⟩, step149429⟩, True.intro⟩, True.intro⟩, step149430⟩, step149431⟩, True.intro⟩, step149432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87500 : Forces 13 101 10 [1,6,0,0,4,8,0,0,0,9,3,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step87501 : Forces 13 101 10 [1,6,0,0,4,0,8,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step149433 : Forces 13 101 11 [1,6,9,0,4,0,8,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step149434 : Forces 13 101 11 [1,6,9,10,4,0,8,0,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x32ca64a0e4473143188)] ?_
  decide +kernel

theorem step227915 : Forces 13 101 12 [1,6,9,0,4,10,8,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19659250712830841478a41852082902),(1,p 0xcb2992838841868841842082102),(1,p 0x6534c841c2908)] ?_
  decide +kernel

theorem step227916 : Forces 13 101 12 [1,6,9,11,4,10,8,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step321224 : Forces 13 101 13 [1,6,9,0,4,10,8,11,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step321225 : Forces 13 101 13 [1,6,9,12,4,10,8,11,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step389122 : Forces 13 101 14 [1,6,9,0,4,10,8,11,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step389123 : Forces 13 101 14 [1,6,9,13,4,10,8,11,12,0,3,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step389124 : Forces 13 101 14 [1,6,9,0,4,10,8,11,12,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step321226 : Forces 13 101 13 [1,6,9,0,4,10,8,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step389122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389123⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321227 : Forces 13 101 13 [1,6,9,0,4,10,8,11,0,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step227917 : Forces 13 101 12 [1,6,9,0,4,10,8,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step321224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321225⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321226⟩, step321227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321228 : Forces 13 101 13 [1,6,9,0,4,10,8,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step321229 : Forces 13 101 13 [1,6,9,12,4,10,8,0,11,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step389125 : Forces 13 101 14 [1,6,9,0,4,10,8,12,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step389126 : Forces 13 101 14 [1,6,9,13,4,10,8,12,11,0,3,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step389127 : Forces 13 101 14 [1,6,9,0,4,10,8,12,11,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step321230 : Forces 13 101 13 [1,6,9,0,4,10,8,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step389125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321231 : Forces 13 101 13 [1,6,9,0,4,10,8,0,11,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step227918 : Forces 13 101 12 [1,6,9,0,4,10,8,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step321228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321229⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321230⟩, True.intro⟩, step321231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227919 : Forces 13 101 12 [1,6,9,0,4,10,8,0,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step149435 : Forces 13 101 11 [1,6,9,0,4,10,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step227915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step227916⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227917⟩, step227918⟩, step227919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227920 : Forces 13 101 12 [1,6,9,0,4,0,8,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step227921 : Forces 13 101 12 [1,6,9,11,4,0,8,10,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step227922 : Forces 13 101 12 [1,6,9,0,4,11,8,10,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step321232 : Forces 13 101 13 [1,6,9,0,4,0,8,10,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step321233 : Forces 13 101 13 [1,6,9,12,4,0,8,10,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step321234 : Forces 13 101 13 [1,6,9,0,4,12,8,10,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step321235 : Forces 13 101 13 [1,6,9,0,4,0,8,10,11,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step227923 : Forces 13 101 12 [1,6,9,0,4,0,8,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step321232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321233⟩, True.intro⟩, step321234⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227924 : Forces 13 101 12 [1,6,9,0,4,0,8,10,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step149436 : Forces 13 101 11 [1,6,9,0,4,0,8,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step227920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step227921⟩, True.intro⟩, step227922⟩, True.intro⟩, True.intro⟩, step227923⟩, step227924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227925 : Forces 13 101 12 [1,6,9,0,4,0,8,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step227926 : Forces 13 101 12 [1,6,9,11,4,0,8,0,10,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step227927 : Forces 13 101 12 [1,6,9,0,4,11,8,0,10,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step321236 : Forces 13 101 13 [1,6,9,0,4,0,8,11,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step321237 : Forces 13 101 13 [1,6,9,12,4,0,8,11,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step321238 : Forces 13 101 13 [1,6,9,0,4,12,8,11,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step321239 : Forces 13 101 13 [1,6,9,0,4,0,8,11,10,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step227928 : Forces 13 101 12 [1,6,9,0,4,0,8,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step321236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321237⟩, True.intro⟩, step321238⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227929 : Forces 13 101 12 [1,6,9,0,4,0,8,0,10,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step149437 : Forces 13 101 11 [1,6,9,0,4,0,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step227925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step227926⟩, True.intro⟩, step227927⟩, True.intro⟩, step227928⟩, True.intro⟩, step227929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149438 : Forces 13 101 11 [1,6,9,0,4,0,8,0,0,10,3,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step87502 : Forces 13 101 10 [1,6,9,0,4,0,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step149433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149434⟩, True.intro⟩, step149435⟩, True.intro⟩, step149436⟩, step149437⟩, step149438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149439 : Forces 13 101 11 [1,6,0,9,4,0,8,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step149440 : Forces 13 101 11 [1,6,10,9,4,0,8,0,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x32ca64a0e4473143188)] ?_
  decide +kernel

theorem step227930 : Forces 13 101 12 [1,6,0,9,4,10,8,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step227931 : Forces 13 101 12 [1,6,11,9,4,10,8,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step321240 : Forces 13 101 13 [1,6,0,9,4,10,8,11,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step321241 : Forces 13 101 13 [1,6,12,9,4,10,8,11,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step321242 : Forces 13 101 13 [1,6,0,9,4,10,8,11,12,0,3,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step321243 : Forces 13 101 13 [1,6,0,9,4,10,8,11,0,12,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step227932 : Forces 13 101 12 [1,6,0,9,4,10,8,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step321240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321242⟩, step321243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321244 : Forces 13 101 13 [1,6,0,9,4,10,8,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step321245 : Forces 13 101 13 [1,6,12,9,4,10,8,0,11,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step321246 : Forces 13 101 13 [1,6,0,9,4,10,8,12,11,0,3,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step321247 : Forces 13 101 13 [1,6,0,9,4,10,8,0,11,12,3,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step227933 : Forces 13 101 12 [1,6,0,9,4,10,8,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step321244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321245⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321246⟩, True.intro⟩, step321247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227934 : Forces 13 101 12 [1,6,0,9,4,10,8,0,0,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step149441 : Forces 13 101 11 [1,6,0,9,4,10,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step227930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227932⟩, step227933⟩, step227934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227935 : Forces 13 101 12 [1,6,0,9,4,0,8,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step227936 : Forces 13 101 12 [1,6,11,9,4,0,8,10,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step321248 : Forces 13 101 13 [1,6,0,9,4,11,8,10,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step321249 : Forces 13 101 13 [1,6,12,9,4,11,8,10,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step425427 : Forces 13 101 15 [1,6,0,9,4,11,8,10,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425428 : Forces 13 101 15 [1,6,14,9,4,11,8,10,12,0,3,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step425429 : Forces 13 101 15 [1,6,0,9,4,11,8,10,12,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step389128 : Forces 13 101 14 [1,6,0,9,4,11,8,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step425427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321250 : Forces 13 101 13 [1,6,0,9,4,11,8,10,12,0,3,2] [] Required := by
  refine advance 3 5 ?_ step389128
  decide +kernel

theorem step321251 : Forces 13 101 13 [1,6,0,9,4,11,8,10,0,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step227937 : Forces 13 101 12 [1,6,0,9,4,11,8,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step321248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321249⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321250⟩, step321251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321252 : Forces 13 101 13 [1,6,0,9,4,0,8,10,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step321253 : Forces 13 101 13 [1,6,12,9,4,0,8,10,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step425430 : Forces 13 101 15 [1,6,0,9,4,12,8,10,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425431 : Forces 13 101 15 [1,6,14,9,4,12,8,10,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step425432 : Forces 13 101 15 [1,6,0,9,4,12,8,10,11,14,3,2] [] Required := by
  refine collision 5 8 8 12 30 ?_
  decide +kernel

theorem step389129 : Forces 13 101 14 [1,6,0,9,4,12,8,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step425430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425431⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321254 : Forces 13 101 13 [1,6,0,9,4,12,8,10,11,0,3,2] [] Required := by
  refine advance 3 5 ?_ step389129
  decide +kernel

theorem step425433 : Forces 13 101 15 [1,6,0,9,4,0,8,10,11,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step425434 : Forces 13 101 15 [1,6,14,9,4,0,8,10,11,12,3,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step425435 : Forces 13 101 15 [1,6,0,9,4,14,8,10,11,12,3,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step389130 : Forces 13 101 14 [1,6,0,9,4,0,8,10,11,12,3,2] [] Required := by
  refine splitGap ?_ step425433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425434⟩, True.intro⟩, True.intro⟩, step425435⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321255 : Forces 13 101 13 [1,6,0,9,4,0,8,10,11,12,3,2] [] Required := by
  refine advance 3 5 ?_ step389130
  decide +kernel

theorem step227938 : Forces 13 101 12 [1,6,0,9,4,0,8,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step321252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321253⟩, True.intro⟩, True.intro⟩, step321254⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321256 : Forces 13 101 13 [1,6,0,9,4,0,8,10,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step321257 : Forces 13 101 13 [1,6,12,9,4,0,8,10,0,11,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step321258 : Forces 13 101 13 [1,6,0,9,4,12,8,10,0,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step441930 : Forces 13 101 16 [1,6,0,9,4,0,8,10,12,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step441931 : Forces 13 101 16 [1,6,15,9,4,0,8,10,12,11,3,2] [] Required := by
  refine collision 2 5 8 12 28 ?_
  decide +kernel

theorem step441932 : Forces 13 101 16 [1,6,0,9,4,15,8,10,12,11,3,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step425436 : Forces 13 101 15 [1,6,0,9,4,0,8,10,12,11,3,2] [] Required := by
  refine splitGap ?_ step441930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441931⟩, True.intro⟩, True.intro⟩, step441932⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389131 : Forces 13 101 14 [1,6,0,9,4,0,8,10,12,11,3,2] [] Required := by
  refine advance 9 11 ?_ step425436
  decide +kernel

theorem step321259 : Forces 13 101 13 [1,6,0,9,4,0,8,10,12,11,3,2] [] Required := by
  refine advance 3 5 ?_ step389131
  decide +kernel

theorem step227939 : Forces 13 101 12 [1,6,0,9,4,0,8,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step321256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321257⟩, True.intro⟩, True.intro⟩, step321258⟩, True.intro⟩, True.intro⟩, step321259⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149442 : Forces 13 101 11 [1,6,0,9,4,0,8,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step227935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227936⟩, True.intro⟩, True.intro⟩, step227937⟩, True.intro⟩, True.intro⟩, step227938⟩, step227939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227940 : Forces 13 101 12 [1,6,0,9,4,0,8,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step227941 : Forces 13 101 12 [1,6,11,9,4,0,8,0,10,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step321260 : Forces 13 101 13 [1,6,0,9,4,11,8,0,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step321261 : Forces 13 101 13 [1,6,12,9,4,11,8,0,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step425437 : Forces 13 101 15 [1,6,0,9,4,11,8,12,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425438 : Forces 13 101 15 [1,6,14,9,4,11,8,12,10,0,3,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step425439 : Forces 13 101 15 [1,6,0,9,4,11,8,12,10,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step389132 : Forces 13 101 14 [1,6,0,9,4,11,8,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step425437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425438⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321262 : Forces 13 101 13 [1,6,0,9,4,11,8,12,10,0,3,2] [] Required := by
  refine advance 3 5 ?_ step389132
  decide +kernel

theorem step321263 : Forces 13 101 13 [1,6,0,9,4,11,8,0,10,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step227942 : Forces 13 101 12 [1,6,0,9,4,11,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step321260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321261⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321262⟩, True.intro⟩, step321263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321264 : Forces 13 101 13 [1,6,0,9,4,0,8,11,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step321265 : Forces 13 101 13 [1,6,12,9,4,0,8,11,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step425440 : Forces 13 101 15 [1,6,0,9,4,12,8,11,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425441 : Forces 13 101 15 [1,6,14,9,4,12,8,11,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step425442 : Forces 13 101 15 [1,6,0,9,4,12,8,11,10,14,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step389133 : Forces 13 101 14 [1,6,0,9,4,12,8,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step425440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321266 : Forces 13 101 13 [1,6,0,9,4,12,8,11,10,0,3,2] [] Required := by
  refine advance 3 5 ?_ step389133
  decide +kernel

theorem step425443 : Forces 13 101 15 [1,6,0,9,4,0,8,11,10,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step425444 : Forces 13 101 15 [1,6,14,9,4,0,8,11,10,12,3,2] [] Required := by
  refine collision 2 5 8 12 27 ?_
  decide +kernel

theorem step425445 : Forces 13 101 15 [1,6,0,9,4,14,8,11,10,12,3,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step389134 : Forces 13 101 14 [1,6,0,9,4,0,8,11,10,12,3,2] [] Required := by
  refine splitGap ?_ step425443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425444⟩, True.intro⟩, True.intro⟩, step425445⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321267 : Forces 13 101 13 [1,6,0,9,4,0,8,11,10,12,3,2] [] Required := by
  refine advance 3 5 ?_ step389134
  decide +kernel

theorem step227943 : Forces 13 101 12 [1,6,0,9,4,0,8,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step321264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321265⟩, True.intro⟩, True.intro⟩, step321266⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321268 : Forces 13 101 13 [1,6,0,9,4,0,8,0,10,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step321269 : Forces 13 101 13 [1,6,12,9,4,0,8,0,10,11,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step321270 : Forces 13 101 13 [1,6,0,9,4,12,8,0,10,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step441933 : Forces 13 101 16 [1,6,0,9,4,0,8,12,10,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step441934 : Forces 13 101 16 [1,6,15,9,4,0,8,12,10,11,3,2] [] Required := by
  refine collision 2 4 8 11 24 ?_
  decide +kernel

theorem step441935 : Forces 13 101 16 [1,6,0,9,4,15,8,12,10,11,3,2] [] Required := by
  refine collision 3 7 7 11 36 ?_
  decide +kernel

theorem step425446 : Forces 13 101 15 [1,6,0,9,4,0,8,12,10,11,3,2] [] Required := by
  refine splitGap ?_ step441933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441934⟩, True.intro⟩, True.intro⟩, step441935⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389135 : Forces 13 101 14 [1,6,0,9,4,0,8,12,10,11,3,2] [] Required := by
  refine advance 9 11 ?_ step425446
  decide +kernel

theorem step321271 : Forces 13 101 13 [1,6,0,9,4,0,8,12,10,11,3,2] [] Required := by
  refine advance 3 5 ?_ step389135
  decide +kernel

theorem step227944 : Forces 13 101 12 [1,6,0,9,4,0,8,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step321268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321269⟩, True.intro⟩, True.intro⟩, step321270⟩, True.intro⟩, step321271⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149443 : Forces 13 101 11 [1,6,0,9,4,0,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step227940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227941⟩, True.intro⟩, True.intro⟩, step227942⟩, True.intro⟩, step227943⟩, True.intro⟩, step227944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149444 : Forces 13 101 11 [1,6,0,9,4,0,8,0,0,10,3,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step87503 : Forces 13 101 10 [1,6,0,9,4,0,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step149439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149440⟩, True.intro⟩, True.intro⟩, step149441⟩, True.intro⟩, step149442⟩, step149443⟩, step149444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149445 : Forces 13 101 11 [1,6,0,0,4,9,8,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step149446 : Forces 13 101 11 [1,6,10,0,4,9,8,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step227945 : Forces 13 101 12 [1,6,0,10,4,9,8,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step227946 : Forces 13 101 12 [1,6,11,10,4,9,8,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step321272 : Forces 13 101 13 [1,6,0,10,4,9,8,11,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step321273 : Forces 13 101 13 [1,6,12,10,4,9,8,11,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step321274 : Forces 13 101 13 [1,6,0,10,4,9,8,11,12,0,3,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step321275 : Forces 13 101 13 [1,6,0,10,4,9,8,11,0,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step227947 : Forces 13 101 12 [1,6,0,10,4,9,8,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step321272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321273⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321274⟩, step321275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321276 : Forces 13 101 13 [1,6,0,10,4,9,8,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step321277 : Forces 13 101 13 [1,6,12,10,4,9,8,0,11,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step321278 : Forces 13 101 13 [1,6,0,10,4,9,8,12,11,0,3,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step321279 : Forces 13 101 13 [1,6,0,10,4,9,8,0,11,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step227948 : Forces 13 101 12 [1,6,0,10,4,9,8,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step321276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321277⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321278⟩, True.intro⟩, step321279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227949 : Forces 13 101 12 [1,6,0,10,4,9,8,0,0,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step149447 : Forces 13 101 11 [1,6,0,10,4,9,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step227945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227947⟩, step227948⟩, step227949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227950 : Forces 13 101 12 [1,6,0,0,4,9,8,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step227951 : Forces 13 101 12 [1,6,11,0,4,9,8,10,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step321280 : Forces 13 101 13 [1,6,0,11,4,9,8,10,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step321281 : Forces 13 101 13 [1,6,12,11,4,9,8,10,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step425447 : Forces 13 101 15 [1,6,0,11,4,9,8,10,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425448 : Forces 13 101 15 [1,6,14,11,4,9,8,10,12,0,3,2] [] Required := by
  refine collision 1 4 4 8 31 ?_
  decide +kernel

theorem step425449 : Forces 13 101 15 [1,6,0,11,4,9,8,10,12,14,3,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step389136 : Forces 13 101 14 [1,6,0,11,4,9,8,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step425447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425448⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321282 : Forces 13 101 13 [1,6,0,11,4,9,8,10,12,0,3,2] [] Required := by
  refine advance 4 6 ?_ step389136
  decide +kernel

theorem step321283 : Forces 13 101 13 [1,6,0,11,4,9,8,10,0,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step227952 : Forces 13 101 12 [1,6,0,11,4,9,8,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step321280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321282⟩, step321283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227953 : Forces 13 101 12 [1,6,0,0,4,9,8,10,11,0,3,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step321284 : Forces 13 101 13 [1,6,0,0,4,9,8,10,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step321285 : Forces 13 101 13 [1,6,12,0,4,9,8,10,0,11,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step321286 : Forces 13 101 13 [1,6,0,12,4,9,8,10,0,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step441936 : Forces 13 101 16 [1,6,0,0,4,9,8,10,12,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step441937 : Forces 13 101 16 [1,6,15,0,4,9,8,10,12,11,3,2] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step441938 : Forces 13 101 16 [1,6,0,15,4,9,8,10,12,11,3,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step425450 : Forces 13 101 15 [1,6,0,0,4,9,8,10,12,11,3,2] [] Required := by
  refine splitGap ?_ step441936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441937⟩, step441938⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389137 : Forces 13 101 14 [1,6,0,0,4,9,8,10,12,11,3,2] [] Required := by
  refine advance 9 11 ?_ step425450
  decide +kernel

theorem step321287 : Forces 13 101 13 [1,6,0,0,4,9,8,10,12,11,3,2] [] Required := by
  refine advance 4 6 ?_ step389137
  decide +kernel

theorem step227954 : Forces 13 101 12 [1,6,0,0,4,9,8,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step321284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321285⟩, step321286⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321287⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149448 : Forces 13 101 11 [1,6,0,0,4,9,8,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step227950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227951⟩, step227952⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227953⟩, step227954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227955 : Forces 13 101 12 [1,6,0,0,4,9,8,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step227956 : Forces 13 101 12 [1,6,11,0,4,9,8,0,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step321288 : Forces 13 101 13 [1,6,0,11,4,9,8,0,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step321289 : Forces 13 101 13 [1,6,12,11,4,9,8,0,10,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step425451 : Forces 13 101 15 [1,6,0,11,4,9,8,12,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425452 : Forces 13 101 15 [1,6,14,11,4,9,8,12,10,0,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step425453 : Forces 13 101 15 [1,6,0,11,4,9,8,12,10,14,3,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step389138 : Forces 13 101 14 [1,6,0,11,4,9,8,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step425451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425452⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321290 : Forces 13 101 13 [1,6,0,11,4,9,8,12,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step389138
  decide +kernel

theorem step321291 : Forces 13 101 13 [1,6,0,11,4,9,8,0,10,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step227957 : Forces 13 101 12 [1,6,0,11,4,9,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step321288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321289⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321290⟩, True.intro⟩, step321291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227958 : Forces 13 101 12 [1,6,0,0,4,9,8,11,10,0,3,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step227959 : Forces 13 101 12 [1,6,0,0,4,9,8,0,10,11,3,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step149449 : Forces 13 101 11 [1,6,0,0,4,9,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step227955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227956⟩, step227957⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227958⟩, True.intro⟩, step227959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149450 : Forces 13 101 11 [1,6,0,0,4,9,8,0,0,10,3,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step87504 : Forces 13 101 10 [1,6,0,0,4,9,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step149445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149446⟩, step149447⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149448⟩, step149449⟩, step149450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149451 : Forces 13 101 11 [1,6,0,0,4,0,8,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step149452 : Forces 13 101 11 [1,6,10,0,4,0,8,9,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step227960 : Forces 13 101 12 [1,6,0,10,4,0,8,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step227961 : Forces 13 101 12 [1,6,11,10,4,0,8,9,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step321292 : Forces 13 101 13 [1,6,0,10,4,11,8,9,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step321293 : Forces 13 101 13 [1,6,12,10,4,11,8,9,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step389139 : Forces 13 101 14 [1,6,0,10,4,11,8,9,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step389140 : Forces 13 101 14 [1,6,13,10,4,11,8,9,12,0,3,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step389141 : Forces 13 101 14 [1,6,0,10,4,11,8,9,12,13,3,2] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step321294 : Forces 13 101 13 [1,6,0,10,4,11,8,9,12,0,3,2] [] Required := by
  refine splitGap ?_ step389139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321295 : Forces 13 101 13 [1,6,0,10,4,11,8,9,0,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step227962 : Forces 13 101 12 [1,6,0,10,4,11,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step321292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321293⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321294⟩, step321295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321296 : Forces 13 101 13 [1,6,0,10,4,0,8,9,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step321297 : Forces 13 101 13 [1,6,12,10,4,0,8,9,11,0,3,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step321298 : Forces 13 101 13 [1,6,0,10,4,12,8,9,11,0,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step321299 : Forces 13 101 13 [1,6,0,10,4,0,8,9,11,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step227963 : Forces 13 101 12 [1,6,0,10,4,0,8,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step321296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321297⟩, True.intro⟩, True.intro⟩, step321298⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227964 : Forces 13 101 12 [1,6,0,10,4,0,8,9,0,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step149453 : Forces 13 101 11 [1,6,0,10,4,0,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step227960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227961⟩, True.intro⟩, True.intro⟩, step227962⟩, True.intro⟩, True.intro⟩, step227963⟩, step227964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227965 : Forces 13 101 12 [1,6,0,0,4,10,8,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step227966 : Forces 13 101 12 [1,6,11,0,4,10,8,9,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step321300 : Forces 13 101 13 [1,6,0,11,4,10,8,9,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step321301 : Forces 13 101 13 [1,6,12,11,4,10,8,9,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step389142 : Forces 13 101 14 [1,6,0,11,4,10,8,9,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step389143 : Forces 13 101 14 [1,6,13,11,4,10,8,9,12,0,3,2] [] Required := by
  refine collision 0 4 4 8 31 ?_
  decide +kernel

theorem step389144 : Forces 13 101 14 [1,6,0,11,4,10,8,9,12,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step321302 : Forces 13 101 13 [1,6,0,11,4,10,8,9,12,0,3,2] [] Required := by
  refine splitGap ?_ step389142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389143⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321303 : Forces 13 101 13 [1,6,0,11,4,10,8,9,0,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step227967 : Forces 13 101 12 [1,6,0,11,4,10,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step321300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321301⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321302⟩, step321303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321304 : Forces 13 101 13 [1,6,0,0,4,10,8,9,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step321305 : Forces 13 101 13 [1,6,12,0,4,10,8,9,11,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step389145 : Forces 13 101 14 [1,6,0,12,4,10,8,9,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step389146 : Forces 13 101 14 [1,6,13,12,4,10,8,9,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step389147 : Forces 13 101 14 [1,6,0,12,4,10,8,9,11,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step321306 : Forces 13 101 13 [1,6,0,12,4,10,8,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step389145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321307 : Forces 13 101 13 [1,6,0,0,4,10,8,9,11,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step227968 : Forces 13 101 12 [1,6,0,0,4,10,8,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step321304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321305⟩, step321306⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227969 : Forces 13 101 12 [1,6,0,0,4,10,8,9,0,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step149454 : Forces 13 101 11 [1,6,0,0,4,10,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step227965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227966⟩, step227967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227968⟩, step227969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227970 : Forces 13 101 12 [1,6,0,0,4,0,8,9,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step227971 : Forces 13 101 12 [1,6,11,0,4,0,8,9,10,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step321308 : Forces 13 101 13 [1,6,0,11,4,0,8,9,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step321309 : Forces 13 101 13 [1,6,12,11,4,0,8,9,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step321310 : Forces 13 101 13 [1,6,0,11,4,12,8,9,10,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step321311 : Forces 13 101 13 [1,6,0,11,4,0,8,9,10,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step227972 : Forces 13 101 12 [1,6,0,11,4,0,8,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step321308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321309⟩, True.intro⟩, True.intro⟩, step321310⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227973 : Forces 13 101 12 [1,6,0,0,4,11,8,9,10,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step321312 : Forces 13 101 13 [1,6,0,0,4,0,8,9,10,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step321313 : Forces 13 101 13 [1,6,12,0,4,0,8,9,10,11,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step321314 : Forces 13 101 13 [1,6,0,12,4,0,8,9,10,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step321315 : Forces 13 101 13 [1,6,0,0,4,12,8,9,10,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step227974 : Forces 13 101 12 [1,6,0,0,4,0,8,9,10,11,3,2] [] Required := by
  refine splitGap ?_ step321312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321313⟩, step321314⟩, True.intro⟩, step321315⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149455 : Forces 13 101 11 [1,6,0,0,4,0,8,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step227970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227971⟩, step227972⟩, True.intro⟩, step227973⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227975 : Forces 13 101 12 [1,6,0,0,4,0,8,9,0,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step227976 : Forces 13 101 12 [1,6,11,0,4,0,8,9,0,10,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step227977 : Forces 13 101 12 [1,6,0,11,4,0,8,9,0,10,3,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step227978 : Forces 13 101 12 [1,6,0,0,4,11,8,9,0,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step321316 : Forces 13 101 13 [1,6,0,0,4,0,8,9,11,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step425454 : Forces 13 101 15 [1,6,12,0,4,0,8,9,11,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step425455 : Forces 13 101 15 [1,6,12,14,4,0,8,9,11,10,3,2] [] Required := by
  refine collision 2 4 8 12 26 ?_
  decide +kernel

theorem step425456 : Forces 13 101 15 [1,6,12,0,4,14,8,9,11,10,3,2] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step389148 : Forces 13 101 14 [1,6,12,0,4,0,8,9,11,10,3,2] [] Required := by
  refine splitGap ?_ step425454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425455⟩, True.intro⟩, step425456⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321317 : Forces 13 101 13 [1,6,12,0,4,0,8,9,11,10,3,2] [] Required := by
  refine advance 9 11 ?_ step389148
  decide +kernel

theorem step425457 : Forces 13 101 15 [1,6,0,12,4,0,8,9,11,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step425458 : Forces 13 101 15 [1,6,14,12,4,0,8,9,11,10,3,2] [] Required := by
  refine collision 2 4 8 12 26 ?_
  decide +kernel

theorem step425459 : Forces 13 101 15 [1,6,0,12,4,14,8,9,11,10,3,2] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step389149 : Forces 13 101 14 [1,6,0,12,4,0,8,9,11,10,3,2] [] Required := by
  refine splitGap ?_ step425457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425458⟩, True.intro⟩, True.intro⟩, step425459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321318 : Forces 13 101 13 [1,6,0,12,4,0,8,9,11,10,3,2] [] Required := by
  refine advance 9 11 ?_ step389149
  decide +kernel

theorem step321319 : Forces 13 101 13 [1,6,0,0,4,12,8,9,11,10,3,2] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step227979 : Forces 13 101 12 [1,6,0,0,4,0,8,9,11,10,3,2] [] Required := by
  refine splitGap ?_ step321316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321317⟩, step321318⟩, True.intro⟩, step321319⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149456 : Forces 13 101 11 [1,6,0,0,4,0,8,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step227975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227976⟩, step227977⟩, True.intro⟩, step227978⟩, True.intro⟩, True.intro⟩, step227979⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87505 : Forces 13 101 10 [1,6,0,0,4,0,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step149451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149452⟩, step149453⟩, True.intro⟩, step149454⟩, True.intro⟩, True.intro⟩, step149455⟩, step149456⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
