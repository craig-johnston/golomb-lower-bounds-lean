import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step36571 : Forces 13 101 9 [1,0,0,7,3,0,0,0,5,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca699062873105962882),(1,p 0x64c5249a688e62863104922082),(1,p 0x62944d13c631438e1882)] ?_
  decide +kernel

theorem step214309 : Forces 13 101 12 [1,8,0,7,3,0,0,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step214310 : Forces 13 101 12 [1,8,11,7,3,0,0,0,5,0,4,2] [] Required := by
  refine priced 10000 [(667,p 0x3262926534c83143988),(666,p 0x3262924d34473143188)] ?_
  decide +kernel

theorem step306827 : Forces 13 101 13 [1,8,0,7,3,11,0,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step306828 : Forces 13 101 13 [1,8,12,7,3,11,0,0,5,0,4,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step379410 : Forces 13 101 14 [1,8,0,7,3,11,12,0,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step379411 : Forces 13 101 14 [1,8,13,7,3,11,12,0,5,0,4,2] [] Required := by
  refine collision 2 5 5 7 23 ?_
  decide +kernel

theorem step379412 : Forces 13 101 14 [1,8,0,7,3,11,12,13,5,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step439136 : Forces 13 101 16 [1,8,0,7,3,11,12,0,5,13,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step439137 : Forces 13 101 16 [1,8,15,7,3,11,12,0,5,13,4,2] [] Required := by
  refine collision 0 3 8 12 24 ?_
  decide +kernel

theorem step439138 : Forces 13 101 16 [1,8,0,7,3,11,12,15,5,13,4,2] [] Required := by
  refine collision 3 7 7 10 33 ?_
  decide +kernel

theorem step419665 : Forces 13 101 15 [1,8,0,7,3,11,12,0,5,13,4,2] [] Required := by
  refine splitGap ?_ step439136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439138⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379413 : Forces 13 101 14 [1,8,0,7,3,11,12,0,5,13,4,2] [] Required := by
  refine advance 4 6 ?_ step419665
  decide +kernel

theorem step306829 : Forces 13 101 13 [1,8,0,7,3,11,12,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step379410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379411⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379412⟩, True.intro⟩, step379413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306830 : Forces 13 101 13 [1,8,0,7,3,11,0,12,5,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730839439c834518828c2),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step306831 : Forces 13 101 13 [1,8,0,7,3,11,0,0,5,12,4,2] [] Required := by
  refine collision 3 6 8 11 21 ?_
  decide +kernel

theorem step214311 : Forces 13 101 12 [1,8,0,7,3,11,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step306827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306828⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306829⟩, step306830⟩, True.intro⟩, step306831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306832 : Forces 13 101 13 [1,8,0,7,3,0,11,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step306833 : Forces 13 101 13 [1,8,12,7,3,0,11,0,5,0,4,2] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step379414 : Forces 13 101 14 [1,8,0,7,3,12,11,0,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step379415 : Forces 13 101 14 [1,8,13,7,3,12,11,0,5,0,4,2] [] Required := by
  refine collision 2 5 5 7 23 ?_
  decide +kernel

theorem step379416 : Forces 13 101 14 [1,8,0,7,3,12,11,13,5,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step379417 : Forces 13 101 14 [1,8,0,7,3,12,11,0,5,13,4,2] [] Required := by
  refine collision 3 6 8 11 22 ?_
  decide +kernel

theorem step306834 : Forces 13 101 13 [1,8,0,7,3,12,11,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step379414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379415⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379416⟩, True.intro⟩, step379417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306835 : Forces 13 101 13 [1,8,0,7,3,0,11,12,5,0,4,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520528e4c8314398834518828c2),(527,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step379418 : Forces 13 101 14 [1,8,0,7,3,0,11,0,5,12,4,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step379419 : Forces 13 101 14 [1,8,13,7,3,0,11,0,5,12,4,2] [] Required := by
  refine collision 2 5 8 12 23 ?_
  decide +kernel

theorem step379420 : Forces 13 101 14 [1,8,0,7,3,13,11,0,5,12,4,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step379421 : Forces 13 101 14 [1,8,0,7,3,0,11,13,5,12,4,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step306836 : Forces 13 101 13 [1,8,0,7,3,0,11,0,5,12,4,2] [] Required := by
  refine splitGap ?_ step379418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379419⟩, True.intro⟩, True.intro⟩, step379420⟩, True.intro⟩, step379421⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214312 : Forces 13 101 12 [1,8,0,7,3,0,11,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step306832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306833⟩, True.intro⟩, True.intro⟩, step306834⟩, True.intro⟩, step306835⟩, True.intro⟩, step306836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214313 : Forces 13 101 12 [1,8,0,7,3,0,0,11,5,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step214314 : Forces 13 101 12 [1,8,0,7,3,0,0,0,5,11,4,2] [] Required := by
  refine priced 9998 [(833,p 0x5d33c731439882c518828c2),(2500,p 0x4cf34631418c6)] ?_
  decide +kernel

theorem step137529 : Forces 13 101 11 [1,8,0,7,3,0,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step214309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214310⟩, True.intro⟩, True.intro⟩, step214311⟩, step214312⟩, step214313⟩, True.intro⟩, step214314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77318 : Forces 13 101 10 [1,8,0,7,3,0,0,0,5,0,4,2] [] Required := by
  refine advance 3 5 ?_ step137529
  decide +kernel

theorem step36572 : Forces 13 101 9 [1,8,0,7,3,0,0,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step77318
  decide +kernel

theorem step36573 : Forces 13 101 9 [1,0,8,7,3,0,0,0,5,0,4,2] [] Required := by
  refine priced 10000 [(227,p 0x3262926534c8314398818c31a3082),(455,p 0x193149329a6418a1cc4162882),(113,p 0x1931492e9a2398a1cc4162882),(114,p 0x1931492a9a2398a1cc4162882),(114,p 0x1931492a9a2398a18c4162882),(113,p 0x193149269a2398a18c4122082),(114,p 0xc98a4934cd18c5122082)] ?_
  decide +kernel

theorem step36574 : Forces 13 101 9 [1,0,0,7,3,8,0,0,5,0,4,2] [] Required := by
  refine priced 9998 [(952,p 0x32629265324e61072873906962882),(238,p 0xc98a4933c739848a1082),(953,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step36575 : Forces 13 101 9 [1,0,0,7,3,0,8,0,5,0,4,2] [] Required := by
  refine priced 10000 [(714,p 0x32629264a41c99062873106962882),(143,p 0x3262925c941c88e62873106962882),(286,p 0x3262924c941c78e628731058e1882),(1000,p 0xa1082)] ?_
  decide +kernel

theorem step36576 : Forces 13 101 9 [1,0,0,7,3,0,0,8,5,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482699062873105962882)] ?_
  decide +kernel

theorem step36577 : Forces 13 101 9 [1,0,0,7,3,0,0,0,5,8,4,2] [] Required := by
  refine priced 10000 [(667,p 0xca678e62873105962882),(666,p 0xba678e628631058e1882),(667,p 0x99e78c628631038a1082)] ?_
  decide +kernel

theorem step16399 : Forces 13 101 8 [1,0,0,7,3,0,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step36571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36572⟩, step36573⟩, True.intro⟩, True.intro⟩, step36574⟩, step36575⟩, step36576⟩, True.intro⟩, step36577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36578 : Forces 13 101 9 [1,0,0,0,3,7,0,0,5,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc20e51e5962882),(1,p 0x64c5249a641cc1ce51a4922082),(1,p 0x62944d11ce61638e1882)] ?_
  decide +kernel

theorem step214315 : Forces 13 101 12 [1,8,0,0,3,7,0,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step306837 : Forces 13 101 13 [1,8,11,0,3,7,0,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step306838 : Forces 13 101 13 [1,8,11,12,3,7,0,0,5,0,4,2] [] Required := by
  refine priced 10002 [(441,p 0x19314932992730939439c8),(147,p 0xc98a4994c939839ca),(687,p 0xc98a4934c839839ca),(49,p 0xc98a4933c739839ca),(147,p 0x54a52499e39cc)] ?_
  decide +kernel

theorem step306839 : Forces 13 101 13 [1,8,11,0,3,7,12,0,5,0,4,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step379422 : Forces 13 101 14 [1,8,11,0,3,7,0,12,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step379423 : Forces 13 101 14 [1,8,11,13,3,7,0,12,5,0,4,2] [] Required := by
  refine priced 97 [(1,p 0x32629231482649cc20e510720738c39c4),(8,p 0xc98a48c520992730839439c8),(1,p 0x64c524990730839439c8),(1,p 0x32629244839839ca)] ?_
  decide +kernel

theorem step379424 : Forces 13 101 14 [1,8,11,0,3,7,13,12,5,0,4,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step379425 : Forces 13 101 14 [1,8,11,0,3,7,0,12,5,13,4,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step306840 : Forces 13 101 13 [1,8,11,0,3,7,0,12,5,0,4,2] [] Required := by
  refine splitGap ?_ step379422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379423⟩, True.intro⟩, True.intro⟩, step379424⟩, True.intro⟩, True.intro⟩, step379425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306841 : Forces 13 101 13 [1,8,11,0,3,7,0,0,5,12,4,2] [] Required := by
  refine priced 9 [(1,p 0x9a239cc1ce51a2906),(1,p 0x134473982908),(1,p 0x133c73982908)] ?_
  decide +kernel

theorem step214316 : Forces 13 101 12 [1,8,11,0,3,7,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step306837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306838⟩, True.intro⟩, True.intro⟩, step306839⟩, step306840⟩, True.intro⟩, step306841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306842 : Forces 13 101 13 [1,8,0,11,3,7,0,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step306843 : Forces 13 101 13 [1,8,12,11,3,7,0,0,5,0,4,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step379426 : Forces 13 101 14 [1,8,0,11,3,7,12,0,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step379427 : Forces 13 101 14 [1,8,13,11,3,7,12,0,5,0,4,2] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step379428 : Forces 13 101 14 [1,8,0,11,3,7,12,13,5,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step379429 : Forces 13 101 14 [1,8,0,11,3,7,12,0,5,13,4,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step306844 : Forces 13 101 13 [1,8,0,11,3,7,12,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step379426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379427⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379428⟩, True.intro⟩, step379429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306845 : Forces 13 101 13 [1,8,0,11,3,7,0,12,5,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730939439c834518828c2)] ?_
  decide +kernel

theorem step306846 : Forces 13 101 13 [1,8,0,11,3,7,0,0,5,12,4,2] [] Required := by
  refine collision 3 6 8 11 21 ?_
  decide +kernel

theorem step214317 : Forces 13 101 12 [1,8,0,11,3,7,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step306842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306843⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306844⟩, step306845⟩, True.intro⟩, step306846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306847 : Forces 13 101 13 [1,8,0,0,3,7,11,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step306848 : Forces 13 101 13 [1,8,12,0,3,7,11,0,5,0,4,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step379430 : Forces 13 101 14 [1,8,0,12,3,7,11,0,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step379431 : Forces 13 101 14 [1,8,13,12,3,7,11,0,5,0,4,2] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step379432 : Forces 13 101 14 [1,8,0,12,3,7,11,13,5,0,4,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step379433 : Forces 13 101 14 [1,8,0,12,3,7,11,0,5,13,4,2] [] Required := by
  refine collision 3 6 8 11 22 ?_
  decide +kernel

theorem step306849 : Forces 13 101 13 [1,8,0,12,3,7,11,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step379430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379431⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379432⟩, True.intro⟩, step379433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379434 : Forces 13 101 14 [1,8,0,0,3,7,11,12,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step379435 : Forces 13 101 14 [1,8,13,0,3,7,11,12,5,0,4,2] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step379436 : Forces 13 101 14 [1,8,0,13,3,7,11,12,5,0,4,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step379437 : Forces 13 101 14 [1,8,0,0,3,7,11,12,5,13,4,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step306850 : Forces 13 101 13 [1,8,0,0,3,7,11,12,5,0,4,2] [] Required := by
  refine splitGap ?_ step379434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379435⟩, step379436⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306851 : Forces 13 101 13 [1,8,0,0,3,7,11,0,5,12,4,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step214318 : Forces 13 101 12 [1,8,0,0,3,7,11,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step306847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306848⟩, step306849⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306850⟩, True.intro⟩, step306851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306852 : Forces 13 101 13 [1,8,0,0,3,7,0,11,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step379438 : Forces 13 101 14 [1,8,12,0,3,7,0,11,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step379439 : Forces 13 101 14 [1,8,12,13,3,7,0,11,5,0,4,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step379440 : Forces 13 101 14 [1,8,12,0,3,7,13,11,5,0,4,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step419666 : Forces 13 101 15 [1,8,12,0,3,7,0,11,5,13,4,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step419667 : Forces 13 101 15 [1,8,12,14,3,7,0,11,5,13,4,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step419668 : Forces 13 101 15 [1,8,12,0,3,7,14,11,5,13,4,2] [] Required := by
  refine collision 4 7 8 12 24 ?_
  decide +kernel

theorem step379441 : Forces 13 101 14 [1,8,12,0,3,7,0,11,5,13,4,2] [] Required := by
  refine splitGap ?_ step419666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419667⟩, True.intro⟩, True.intro⟩, step419668⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306853 : Forces 13 101 13 [1,8,12,0,3,7,0,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step379438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379439⟩, True.intro⟩, True.intro⟩, step379440⟩, True.intro⟩, True.intro⟩, step379441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306854 : Forces 13 101 13 [1,8,0,12,3,7,0,11,5,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730939439c834518828c2)] ?_
  decide +kernel

theorem step379442 : Forces 13 101 14 [1,8,0,0,3,7,12,11,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step379443 : Forces 13 101 14 [1,8,13,0,3,7,12,11,5,0,4,2] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step379444 : Forces 13 101 14 [1,8,0,13,3,7,12,11,5,0,4,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step379445 : Forces 13 101 14 [1,8,0,0,3,7,12,11,5,13,4,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step306855 : Forces 13 101 13 [1,8,0,0,3,7,12,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step379442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379443⟩, step379444⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306856 : Forces 13 101 13 [1,8,0,0,3,7,0,11,5,12,4,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step214319 : Forces 13 101 12 [1,8,0,0,3,7,0,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step306852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306853⟩, step306854⟩, True.intro⟩, True.intro⟩, step306855⟩, True.intro⟩, True.intro⟩, step306856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214320 : Forces 13 101 12 [1,8,0,0,3,7,0,0,5,11,4,2] [] Required := by
  refine priced 10000 [(1429,p 0x4d11ce60e728d24318818c2),(1428,p 0x4cf1ce60e728d1c318818c2)] ?_
  decide +kernel

theorem step137530 : Forces 13 101 11 [1,8,0,0,3,7,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step214315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214316⟩, step214317⟩, True.intro⟩, True.intro⟩, step214318⟩, step214319⟩, True.intro⟩, step214320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77319 : Forces 13 101 10 [1,8,0,0,3,7,0,0,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step137530
  decide +kernel

theorem step36579 : Forces 13 101 9 [1,8,0,0,3,7,0,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step77319
  decide +kernel

theorem step77320 : Forces 13 101 10 [1,0,8,0,3,7,0,0,5,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step77321 : Forces 13 101 10 [1,9,8,0,3,7,0,0,5,0,4,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step77322 : Forces 13 101 10 [1,0,8,9,3,7,0,0,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step214321 : Forces 13 101 12 [1,0,8,0,3,7,9,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step214322 : Forces 13 101 12 [1,11,8,0,3,7,9,0,5,0,4,2] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step214323 : Forces 13 101 12 [1,0,8,11,3,7,9,0,5,0,4,2] [] Required := by
  refine collision 2 4 4 7 19 ?_
  decide +kernel

theorem step214324 : Forces 13 101 12 [1,0,8,0,3,7,9,11,5,0,4,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step214325 : Forces 13 101 12 [1,0,8,0,3,7,9,0,5,11,4,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step137531 : Forces 13 101 11 [1,0,8,0,3,7,9,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step214321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step214322⟩, True.intro⟩, step214323⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214324⟩, True.intro⟩, step214325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77323 : Forces 13 101 10 [1,0,8,0,3,7,9,0,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step137531
  decide +kernel

theorem step77324 : Forces 13 101 10 [1,0,8,0,3,7,0,9,5,0,4,2] [] Required := by
  refine priced 10001 [(684,p 0x19314918a41324e612728f1883162882),(85,p 0x19314918a41324e612728d18830e1882),(257,p 0x19314918a41320e610728d18830e1882),(85,p 0x19314918a41320e610728d14830e1882),(684,p 0xa1082)] ?_
  decide +kernel

theorem step77325 : Forces 13 101 10 [1,0,8,0,3,7,0,0,5,9,4,2] [] Required := by
  refine priced 10001 [(1364,p 0x5d11ce60e728d14830e1882),(454,p 0x1344739839ca18840e1882),(455,p 0x9a239cc14840e1882),(454,p 0x89e39cc14840a1082)] ?_
  decide +kernel

theorem step36580 : Forces 13 101 9 [1,0,8,0,3,7,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step77320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77321⟩, True.intro⟩, step77322⟩, True.intro⟩, True.intro⟩, step77323⟩, step77324⟩, True.intro⟩, step77325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36581 : Forces 13 101 9 [1,0,0,8,3,7,0,0,5,0,4,2] [] Required := by
  refine priced 9998 [(952,p 0x32629265324e61072873906962882),(238,p 0xc98a4933c739848a1082),(953,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step77326 : Forces 13 101 10 [1,0,0,0,3,7,8,0,5,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step77327 : Forces 13 101 10 [1,9,0,0,3,7,8,0,5,0,4,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step214326 : Forces 13 101 12 [1,0,9,0,3,7,8,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step379446 : Forces 13 101 14 [1,11,9,0,3,7,8,0,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step379447 : Forces 13 101 14 [1,11,9,13,3,7,8,0,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step379448 : Forces 13 101 14 [1,11,9,0,3,7,8,13,5,0,4,2] [] Required := by
  refine collision 4 7 7 9 18 ?_
  decide +kernel

theorem step379449 : Forces 13 101 14 [1,11,9,0,3,7,8,0,5,13,4,2] [] Required := by
  refine collision 4 7 8 10 18 ?_
  decide +kernel

theorem step306857 : Forces 13 101 13 [1,11,9,0,3,7,8,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step379446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379447⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379448⟩, True.intro⟩, step379449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214327 : Forces 13 101 12 [1,11,9,0,3,7,8,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step306857
  decide +kernel

theorem step214328 : Forces 13 101 12 [1,0,9,11,3,7,8,0,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step214329 : Forces 13 101 12 [1,0,9,0,3,7,8,11,5,0,4,2] [] Required := by
  refine priced 10005 [(455,p 0x326292314814a38f1c83162882),(909,p 0xc98a48d14830e1882)] ?_
  decide +kernel

theorem step214330 : Forces 13 101 12 [1,0,9,0,3,7,8,0,5,11,4,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step137532 : Forces 13 101 11 [1,0,9,0,3,7,8,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step214326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step214327⟩, True.intro⟩, step214328⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214329⟩, True.intro⟩, step214330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77328 : Forces 13 101 10 [1,0,9,0,3,7,8,0,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step137532
  decide +kernel

theorem step77329 : Forces 13 101 10 [1,0,0,9,3,7,8,0,5,0,4,2] [] Required := by
  refine priced 5000 [(326,p 0x19314932520e250612828841079a3082),(109,p 0x3262924c841c58e1882),(217,p 0xc96a48942038a1082)] ?_
  decide +kernel

theorem step77330 : Forces 13 101 10 [1,0,0,0,3,7,8,9,5,0,4,2] [] Required := by
  refine priced 10001 [(684,p 0x32629231481e6962882),(342,p 0x32629231481a68e1882),(85,p 0x32629231481a58e1882),(684,p 0x38a1082)] ?_
  decide +kernel

theorem step77331 : Forces 13 101 10 [1,0,0,0,3,7,8,0,5,9,4,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step36582 : Forces 13 101 9 [1,0,0,0,3,7,8,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step77326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77327⟩, step77328⟩, step77329⟩, True.intro⟩, True.intro⟩, True.intro⟩, step77330⟩, True.intro⟩, step77331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36583 : Forces 13 101 9 [1,0,0,0,3,7,0,8,5,0,4,2] [] Required := by
  refine priced 10001 [(38,p 0x32629231482a49cc24e5226962882),(840,p 0x32629231482649cc24e51a6962882),(229,p 0x32629231482649cc20e51a58e1882),(76,p 0x839c38a1082)] ?_
  decide +kernel

theorem step36584 : Forces 13 101 9 [1,0,0,0,3,7,0,0,5,8,4,2] [] Required := by
  refine priced 10001 [(19,p 0xcb259cc28e52679e3882),(114,p 0xca649cc20e51e7962882),(492,p 0xca649cc20e51e5962882),(227,p 0x9a239cc1ce51a58e1882),(890,p 0x4d11ce61638e1882),(228,p 0x44f1ce61638a1082)] ?_
  decide +kernel

theorem step16400 : Forces 13 101 8 [1,0,0,0,3,7,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step36578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36579⟩, step36580⟩, step36581⟩, True.intro⟩, True.intro⟩, step36582⟩, step36583⟩, True.intro⟩, step36584⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
