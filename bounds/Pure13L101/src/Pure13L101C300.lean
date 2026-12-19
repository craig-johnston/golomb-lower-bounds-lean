import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step26143 : Forces 13 101 9 [1,0,5,0,2,0,0,6,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step109635 : Forces 13 101 11 [1,8,5,0,2,0,0,6,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step109636 : Forces 13 101 11 [1,8,5,10,2,0,0,6,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step176453 : Forces 13 101 12 [1,8,5,0,2,10,0,6,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step176454 : Forces 13 101 12 [1,8,5,11,2,10,0,6,0,0,4,3] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step433248 : Forces 13 101 16 [1,8,5,0,2,10,11,6,0,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step433249 : Forces 13 101 16 [1,8,5,15,2,10,11,6,0,0,4,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step433250 : Forces 13 101 16 [1,8,5,0,2,10,11,6,15,0,4,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step433251 : Forces 13 101 16 [1,8,5,0,2,10,11,6,0,15,4,3] [] Required := by
  refine priced 4 [(1,p 0x132528162906)] ?_
  decide +kernel

theorem step406618 : Forces 13 101 15 [1,8,5,0,2,10,11,6,0,0,4,3] [] Required := by
  refine splitGap ?_ step433248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433249⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433250⟩, step433251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354453 : Forces 13 101 14 [1,8,5,0,2,10,11,6,0,0,4,3] [] Required := by
  refine advance 0 3 ?_ step406618
  decide +kernel

theorem step264406 : Forces 13 101 13 [1,8,5,0,2,10,11,6,0,0,4,3] [] Required := by
  refine advance 1 3 ?_ step354453
  decide +kernel

theorem step176455 : Forces 13 101 12 [1,8,5,0,2,10,11,6,0,0,4,3] [] Required := by
  refine advance 4 6 ?_ step264406
  decide +kernel

theorem step176456 : Forces 13 101 12 [1,8,5,0,2,10,0,6,11,0,4,3] [] Required := by
  refine priced 20 [(2,p 0xc98a48c520990730839468c41852082902),(1,p 0xb52839ce),(5,p 0x39ce)] ?_
  decide +kernel

theorem step176457 : Forces 13 101 12 [1,8,5,0,2,10,0,6,0,11,4,3] [] Required := by
  refine priced 2 [(1,p 0x12948739c2908),(1,p 0x94a439ce)] ?_
  decide +kernel

theorem step109637 : Forces 13 101 11 [1,8,5,0,2,10,0,6,0,0,4,3] [] Required := by
  refine splitGap ?_ step176453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176454⟩, True.intro⟩, True.intro⟩, step176455⟩, True.intro⟩, step176456⟩, step176457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176458 : Forces 13 101 12 [1,8,5,0,2,0,10,6,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step176459 : Forces 13 101 12 [1,8,5,11,2,0,10,6,0,0,4,3] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step176460 : Forces 13 101 12 [1,8,5,0,2,11,10,6,0,0,4,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step264407 : Forces 13 101 13 [1,8,5,0,2,0,10,6,11,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step264408 : Forces 13 101 13 [1,8,5,12,2,0,10,6,11,0,4,3] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step264409 : Forces 13 101 13 [1,8,5,0,2,12,10,6,11,0,4,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step264410 : Forces 13 101 13 [1,8,5,0,2,0,10,6,11,12,4,3] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step176461 : Forces 13 101 12 [1,8,5,0,2,0,10,6,11,0,4,3] [] Required := by
  refine splitGap ?_ step264407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264408⟩, True.intro⟩, step264409⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176462 : Forces 13 101 12 [1,8,5,0,2,0,10,6,0,11,4,3] [] Required := by
  refine priced 2 [(1,p 0x264a503463142908)] ?_
  decide +kernel

theorem step109638 : Forces 13 101 11 [1,8,5,0,2,0,10,6,0,0,4,3] [] Required := by
  refine splitGap ?_ step176458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176459⟩, True.intro⟩, step176460⟩, True.intro⟩, True.intro⟩, step176461⟩, step176462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176463 : Forces 13 101 12 [1,8,5,0,2,0,0,6,10,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step176464 : Forces 13 101 12 [1,8,5,11,2,0,0,6,10,0,4,3] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step176465 : Forces 13 101 12 [1,8,5,0,2,11,0,6,10,0,4,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step264411 : Forces 13 101 13 [1,8,5,0,2,0,11,6,10,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step264412 : Forces 13 101 13 [1,8,5,12,2,0,11,6,10,0,4,3] [] Required := by
  refine collision 1 5 6 9 27 ?_
  decide +kernel

theorem step264413 : Forces 13 101 13 [1,8,5,0,2,12,11,6,10,0,4,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step264414 : Forces 13 101 13 [1,8,5,0,2,0,11,6,10,12,4,3] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step176466 : Forces 13 101 12 [1,8,5,0,2,0,11,6,10,0,4,3] [] Required := by
  refine splitGap ?_ step264411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264412⟩, True.intro⟩, step264413⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176467 : Forces 13 101 12 [1,8,5,0,2,0,0,6,10,11,4,3] [] Required := by
  refine priced 2 [(1,p 0x113463142908)] ?_
  decide +kernel

theorem step109639 : Forces 13 101 11 [1,8,5,0,2,0,0,6,10,0,4,3] [] Required := by
  refine splitGap ?_ step176463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176464⟩, True.intro⟩, step176465⟩, step176466⟩, True.intro⟩, True.intro⟩, step176467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109640 : Forces 13 101 11 [1,8,5,0,2,0,0,6,0,10,4,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step57409 : Forces 13 101 10 [1,8,5,0,2,0,0,6,0,0,4,3] [] Required := by
  refine splitGap ?_ step109635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109636⟩, True.intro⟩, step109637⟩, step109638⟩, True.intro⟩, step109639⟩, step109640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26144 : Forces 13 101 9 [1,8,5,0,2,0,0,6,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step57409
  decide +kernel

theorem step26145 : Forces 13 101 9 [1,0,5,8,2,0,0,6,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a09a6418a1cc4162882),(1,p 0x196494a09a2398a18c4122082),(1,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step57410 : Forces 13 101 10 [1,0,5,0,2,8,0,6,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step57411 : Forces 13 101 10 [1,9,5,0,2,8,0,6,0,0,4,3] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step57412 : Forces 13 101 10 [1,0,5,9,2,8,0,6,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step57413 : Forces 13 101 10 [1,0,5,0,2,8,9,6,0,0,4,3] [] Required := by
  refine priced 9998 [(333,p 0x1964c4a0624e31261692932483224082),(1334,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step57414 : Forces 13 101 10 [1,0,5,0,2,8,0,6,9,0,4,3] [] Required := by
  refine priced 9998 [(238,p 0x19314918a41724e612728d18831a3082),(476,p 0x19314918a41724e612728d1883162882),(238,p 0x19314918a41324e612728d1883162882),(953,p 0xa1082)] ?_
  decide +kernel

theorem step176468 : Forces 13 101 12 [1,0,5,0,2,8,0,6,0,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step176469 : Forces 13 101 12 [1,11,5,0,2,8,0,6,0,9,4,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step176470 : Forces 13 101 12 [1,0,5,11,2,8,0,6,0,9,4,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step176471 : Forces 13 101 12 [1,0,5,0,2,8,11,6,0,9,4,3] [] Required := by
  refine priced 10003 [(455,p 0x19312812938d14830e1882),(1818,p 0xa92940b14830e1882),(227,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step176472 : Forces 13 101 12 [1,0,5,0,2,8,0,6,11,9,4,3] [] Required := by
  refine priced 10003 [(357,p 0x1320e610728d1883162882),(1072,p 0x1320e610728d18830e1882)] ?_
  decide +kernel

theorem step109641 : Forces 13 101 11 [1,0,5,0,2,8,0,6,0,9,4,3] [] Required := by
  refine splitGap ?_ step176468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step176469⟩, True.intro⟩, step176470⟩, True.intro⟩, True.intro⟩, step176471⟩, True.intro⟩, step176472⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57415 : Forces 13 101 10 [1,0,5,0,2,8,0,6,0,9,4,3] [] Required := by
  refine advance 4 6 ?_ step109641
  decide +kernel

theorem step26146 : Forces 13 101 9 [1,0,5,0,2,8,0,6,0,0,4,3] [] Required := by
  refine splitGap ?_ step57410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step57411⟩, True.intro⟩, step57412⟩, True.intro⟩, True.intro⟩, step57413⟩, True.intro⟩, step57414⟩, step57415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57416 : Forces 13 101 10 [1,0,5,0,2,0,8,6,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step57417 : Forces 13 101 10 [1,9,5,0,2,0,8,6,0,0,4,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step57418 : Forces 13 101 10 [1,0,5,9,2,0,8,6,0,0,4,3] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step57419 : Forces 13 101 10 [1,0,5,0,2,9,8,6,0,0,4,3] [] Required := by
  refine priced 9998 [(333,p 0x1964c4a0624e31261692932483224082),(1334,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step57420 : Forces 13 101 10 [1,0,5,0,2,0,8,6,9,0,4,3] [] Required := by
  refine priced 68 [(1,p 0x19314918a40c51ca9462911c831a3082),(3,p 0x19314918a40c51c992628f1883162882),(2,p 0xc98a48c520990628f1483162882)] ?_
  decide +kernel

theorem step109642 : Forces 13 101 11 [1,0,5,0,2,0,8,6,0,9,4,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step109643 : Forces 13 101 11 [1,10,5,0,2,0,8,6,0,9,4,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step109644 : Forces 13 101 11 [1,0,5,10,2,0,8,6,0,9,4,3] [] Required := by
  refine priced 10000 [(48,p 0x64c4a05a4e549314418820c31a3082),(104,p 0x64c4a05a4e54931439881cc31a3082),(48,p 0x64c4a05a4e54831439881cc31a3082),(19,p 0x64c4a05a4e44831439881cc3162882),(200,p 0x64c4a05a4e448314318818c3162882),(200,p 0x64c4a0524e448314318818c3162882),(19,p 0x64b4a0524e448314318818c3162882),(19,p 0x192d2822398a18c4162882),(57,p 0xc9694111cc5122082),(38,p 0xc9494111cc5122082),(19,p 0xa94941118c5122082),(915,p 0x14948f18c50e1882)] ?_
  decide +kernel

theorem step109645 : Forces 13 101 11 [1,0,5,0,2,10,8,6,0,9,4,3] [] Required := by
  refine priced 9998 [(381,p 0x64c4a0524e25261292911c831a3082),(466,p 0x19292812938d14830e1882),(975,p 0x264a5014840e1882),(212,p 0x25290a1082)] ?_
  decide +kernel

theorem step109646 : Forces 13 101 11 [1,0,5,0,2,0,8,6,10,9,4,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step57421 : Forces 13 101 10 [1,0,5,0,2,0,8,6,0,9,4,3] [] Required := by
  refine splitGap ?_ step109642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step109643⟩, True.intro⟩, step109644⟩, True.intro⟩, step109645⟩, True.intro⟩, True.intro⟩, step109646⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26147 : Forces 13 101 9 [1,0,5,0,2,0,8,6,0,0,4,3] [] Required := by
  refine splitGap ?_ step57416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step57417⟩, True.intro⟩, step57418⟩, True.intro⟩, step57419⟩, True.intro⟩, True.intro⟩, step57420⟩, step57421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26148 : Forces 13 101 9 [1,0,5,0,2,0,0,6,8,0,4,3] [] Required := by
  refine priced 125 [(1,p 0x32629231482e99262911c831a3082),(7,p 0x32629231482e992628d1883162882),(1,p 0x32629231482a992628d1883162882),(3,p 0x326292314826890628d1883162882),(3,p 0x3cd18c50e1882)] ?_
  decide +kernel

theorem step57422 : Forces 13 101 10 [1,0,5,0,2,0,0,6,0,8,4,3] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step57423 : Forces 13 101 10 [1,9,5,0,2,0,0,6,0,8,4,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step57424 : Forces 13 101 10 [1,0,5,9,2,0,0,6,0,8,4,3] [] Required := by
  refine priced 18 [(1,p 0x64c4a09a6418a1cc4162882),(1,p 0x6494a09a2398a18c4122082),(1,p 0x264a5044f18c50e1882)] ?_
  decide +kernel

theorem step109647 : Forces 13 101 11 [1,0,5,0,2,9,0,6,0,8,4,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step109648 : Forces 13 101 11 [1,10,5,0,2,9,0,6,0,8,4,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step109649 : Forces 13 101 11 [1,0,5,10,2,9,0,6,0,8,4,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step109650 : Forces 13 101 11 [1,0,5,0,2,9,10,6,0,8,4,3] [] Required := by
  refine priced 9998 [(263,p 0x64c4a0624e312618929120831a3082),(1053,p 0xa92940b14830e1882),(789,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step109651 : Forces 13 101 11 [1,0,5,0,2,9,0,6,10,8,4,3] [] Required := by
  refine priced 10001 [(1667,p 0x111ce60e728d14830e1882),(833,p 0x44739839ca14840e1882)] ?_
  decide +kernel

theorem step57425 : Forces 13 101 10 [1,0,5,0,2,9,0,6,0,8,4,3] [] Required := by
  refine splitGap ?_ step109647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step109648⟩, True.intro⟩, step109649⟩, True.intro⟩, True.intro⟩, step109650⟩, True.intro⟩, step109651⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57426 : Forces 13 101 10 [1,0,5,0,2,0,9,6,0,8,4,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step57427 : Forces 13 101 10 [1,0,5,0,2,0,0,6,9,8,4,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step26149 : Forces 13 101 9 [1,0,5,0,2,0,0,6,0,8,4,3] [] Required := by
  refine splitGap ?_ step57422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step57423⟩, True.intro⟩, step57424⟩, True.intro⟩, step57425⟩, step57426⟩, True.intro⟩, step57427⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11911 : Forces 13 101 8 [1,0,5,0,2,0,0,6,0,0,4,3] [] Required := by
  refine splitGap ?_ step26143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step26144⟩, True.intro⟩, step26145⟩, True.intro⟩, step26146⟩, step26147⟩, True.intro⟩, step26148⟩, step26149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5071 : Forces 13 101 7 [1,0,5,0,2,0,0,6,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step11911
  decide +kernel

theorem step26150 : Forces 13 101 9 [1,0,5,0,2,0,0,0,6,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step109652 : Forces 13 101 11 [1,8,5,0,2,0,0,0,6,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step109653 : Forces 13 101 11 [1,8,5,10,2,0,0,0,6,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step176473 : Forces 13 101 12 [1,8,5,0,2,10,0,0,6,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step176474 : Forces 13 101 12 [1,8,5,11,2,10,0,0,6,0,4,3] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step433252 : Forces 13 101 16 [1,8,5,0,2,10,11,0,6,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step433253 : Forces 13 101 16 [1,8,5,15,2,10,11,0,6,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step433254 : Forces 13 101 16 [1,8,5,0,2,10,11,15,6,0,4,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step433255 : Forces 13 101 16 [1,8,5,0,2,10,11,0,6,15,4,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step406619 : Forces 13 101 15 [1,8,5,0,2,10,11,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step433252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433253⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433254⟩, True.intro⟩, step433255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354454 : Forces 13 101 14 [1,8,5,0,2,10,11,0,6,0,4,3] [] Required := by
  refine advance 0 3 ?_ step406619
  decide +kernel

theorem step264415 : Forces 13 101 13 [1,8,5,0,2,10,11,0,6,0,4,3] [] Required := by
  refine advance 1 3 ?_ step354454
  decide +kernel

theorem step176475 : Forces 13 101 12 [1,8,5,0,2,10,11,0,6,0,4,3] [] Required := by
  refine advance 4 6 ?_ step264415
  decide +kernel

theorem step176476 : Forces 13 101 12 [1,8,5,0,2,10,0,11,6,0,4,3] [] Required := by
  refine priced 20 [(2,p 0xc98a48c520990730839468c41852082902),(1,p 0xb52839ce),(5,p 0x39ce)] ?_
  decide +kernel

theorem step176477 : Forces 13 101 12 [1,8,5,0,2,10,0,0,6,11,4,3] [] Required := by
  refine priced 10003 [(667,p 0x32992730939478c41862083102),(666,p 0x2678e73073942908),(1334,p 0x2239ce)] ?_
  decide +kernel

theorem step109654 : Forces 13 101 11 [1,8,5,0,2,10,0,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step176473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176474⟩, True.intro⟩, True.intro⟩, step176475⟩, step176476⟩, True.intro⟩, step176477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176478 : Forces 13 101 12 [1,8,5,0,2,0,10,0,6,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step176479 : Forces 13 101 12 [1,8,5,11,2,0,10,0,6,0,4,3] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step176480 : Forces 13 101 12 [1,8,5,0,2,11,10,0,6,0,4,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step264416 : Forces 13 101 13 [1,8,5,0,2,0,10,11,6,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step264417 : Forces 13 101 13 [1,8,5,12,2,0,10,11,6,0,4,3] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step264418 : Forces 13 101 13 [1,8,5,0,2,12,10,11,6,0,4,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step264419 : Forces 13 101 13 [1,8,5,0,2,0,10,11,6,12,4,3] [] Required := by
  refine priced 4 [(1,p 0xf1cc5162906)] ?_
  decide +kernel

theorem step176481 : Forces 13 101 12 [1,8,5,0,2,0,10,11,6,0,4,3] [] Required := by
  refine splitGap ?_ step264416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264417⟩, True.intro⟩, step264418⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176482 : Forces 13 101 12 [1,8,5,0,2,0,10,0,6,11,4,3] [] Required := by
  refine priced 33 [(1,p 0x2a4a0e3c731468a41852082902),(1,p 0x264a0e3c731458a41852082902),(8,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step109655 : Forces 13 101 11 [1,8,5,0,2,0,10,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step176478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176479⟩, True.intro⟩, step176480⟩, True.intro⟩, step176481⟩, True.intro⟩, step176482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176483 : Forces 13 101 12 [1,8,5,0,2,0,0,10,6,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step176484 : Forces 13 101 12 [1,8,5,11,2,0,0,10,6,0,4,3] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step176485 : Forces 13 101 12 [1,8,5,0,2,11,0,10,6,0,4,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step264420 : Forces 13 101 13 [1,8,5,0,2,0,11,10,6,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step264421 : Forces 13 101 13 [1,8,5,12,2,0,11,10,6,0,4,3] [] Required := by
  refine collision 1 5 6 9 27 ?_
  decide +kernel

theorem step264422 : Forces 13 101 13 [1,8,5,0,2,12,11,10,6,0,4,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step264423 : Forces 13 101 13 [1,8,5,0,2,0,11,10,6,12,4,3] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step176486 : Forces 13 101 12 [1,8,5,0,2,0,11,10,6,0,4,3] [] Required := by
  refine splitGap ?_ step264420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264421⟩, True.intro⟩, step264422⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176487 : Forces 13 101 12 [1,8,5,0,2,0,0,10,6,11,4,3] [] Required := by
  refine priced 2 [(1,p 0x113463142908)] ?_
  decide +kernel

theorem step109656 : Forces 13 101 11 [1,8,5,0,2,0,0,10,6,0,4,3] [] Required := by
  refine splitGap ?_ step176483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176484⟩, True.intro⟩, step176485⟩, step176486⟩, True.intro⟩, True.intro⟩, step176487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109657 : Forces 13 101 11 [1,8,5,0,2,0,0,0,6,10,4,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step57428 : Forces 13 101 10 [1,8,5,0,2,0,0,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step109652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109653⟩, True.intro⟩, step109654⟩, step109655⟩, step109656⟩, True.intro⟩, step109657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26151 : Forces 13 101 9 [1,8,5,0,2,0,0,0,6,0,4,3] [] Required := by
  refine advance 0 2 ?_ step57428
  decide +kernel

theorem step26152 : Forces 13 101 9 [1,0,5,8,2,0,0,0,6,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x193149329a6418a1cc4162882),(1,p 0x193149269a2398a18c4122082),(1,p 0x18a51344f18c50e1882)] ?_
  decide +kernel

theorem step57429 : Forces 13 101 10 [1,0,5,0,2,8,0,0,6,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step57430 : Forces 13 101 10 [1,9,5,0,2,8,0,0,6,0,4,3] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step57431 : Forces 13 101 10 [1,0,5,9,2,8,0,0,6,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step57432 : Forces 13 101 10 [1,0,5,0,2,8,9,0,6,0,4,3] [] Required := by
  refine priced 5000 [(59,p 0x193149325a0e250612828f1c831a3082),(294,p 0x19314932520e250612828f1883162882),(235,p 0x64c524990838b14830e1882),(559,p 0xa1082)] ?_
  decide +kernel

theorem step57433 : Forces 13 101 10 [1,0,5,0,2,8,0,9,6,0,4,3] [] Required := by
  refine priced 9998 [(238,p 0x19314918a41724e612728d18831a3082),(476,p 0x19314918a41724e612728d1883162882),(238,p 0x19314918a41324e612728d1883162882),(953,p 0xa1082)] ?_
  decide +kernel

theorem step57434 : Forces 13 101 10 [1,0,5,0,2,8,0,0,6,9,4,3] [] Required := by
  refine priced 10001 [(1071,p 0x55120e610728d18830e1882),(715,p 0x4d11ce60e728d14830e1882),(714,p 0x111ce70e1882)] ?_
  decide +kernel

theorem step26153 : Forces 13 101 9 [1,0,5,0,2,8,0,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step57429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step57430⟩, True.intro⟩, step57431⟩, True.intro⟩, True.intro⟩, step57432⟩, step57433⟩, True.intro⟩, step57434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57435 : Forces 13 101 10 [1,0,5,0,2,0,8,0,6,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step176488 : Forces 13 101 12 [1,9,5,0,2,0,8,0,6,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step176489 : Forces 13 101 12 [1,9,5,11,2,0,8,0,6,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step264424 : Forces 13 101 13 [1,9,5,0,2,11,8,0,6,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step264425 : Forces 13 101 13 [1,9,5,12,2,11,8,0,6,0,4,3] [] Required := by
  refine collision 2 5 5 7 19 ?_
  decide +kernel

theorem step444919 : Forces 13 101 17 [1,9,5,0,2,11,8,12,6,0,4,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444920 : Forces 13 101 17 [1,9,5,16,2,11,8,12,6,0,4,3] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step444921 : Forces 13 101 17 [1,9,5,0,2,11,8,12,6,16,4,3] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step433256 : Forces 13 101 16 [1,9,5,0,2,11,8,12,6,0,4,3] [] Required := by
  refine splitGap ?_ step444919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444920⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406620 : Forces 13 101 15 [1,9,5,0,2,11,8,12,6,0,4,3] [] Required := by
  refine advance 0 3 ?_ step433256
  decide +kernel

theorem step354455 : Forces 13 101 14 [1,9,5,0,2,11,8,12,6,0,4,3] [] Required := by
  refine advance 1 3 ?_ step406620
  decide +kernel

theorem step264426 : Forces 13 101 13 [1,9,5,0,2,11,8,12,6,0,4,3] [] Required := by
  refine advance 4 6 ?_ step354455
  decide +kernel

theorem step264427 : Forces 13 101 13 [1,9,5,0,2,11,8,0,6,12,4,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step176490 : Forces 13 101 12 [1,9,5,0,2,11,8,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step264424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264425⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264426⟩, True.intro⟩, step264427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176491 : Forces 13 101 12 [1,9,5,0,2,0,8,11,6,0,4,3] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e4c931478c41852082902)] ?_
  decide +kernel

theorem step176492 : Forces 13 101 12 [1,9,5,0,2,0,8,0,6,11,4,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step109658 : Forces 13 101 11 [1,9,5,0,2,0,8,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step176488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176489⟩, True.intro⟩, step176490⟩, True.intro⟩, step176491⟩, True.intro⟩, step176492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57436 : Forces 13 101 10 [1,9,5,0,2,0,8,0,6,0,4,3] [] Required := by
  refine advance 0 2 ?_ step109658
  decide +kernel

theorem step57437 : Forces 13 101 10 [1,0,5,9,2,0,8,0,6,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step57438 : Forces 13 101 10 [1,0,5,0,2,9,8,0,6,0,4,3] [] Required := by
  refine priced 16 [(1,p 0x19314932520e250612828f1c83162882),(1,p 0x64c524992838b14830e1882),(2,p 0xa1082)] ?_
  decide +kernel

theorem step57439 : Forces 13 101 10 [1,0,5,0,2,0,8,9,6,0,4,3] [] Required := by
  refine priced 68 [(1,p 0x19314918a40c51ca9462911c831a3082),(3,p 0x19314918a40c51c992628f1883162882),(2,p 0xc98a48c520990628f1483162882)] ?_
  decide +kernel

theorem step57440 : Forces 13 101 10 [1,0,5,0,2,0,8,0,6,9,4,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step26154 : Forces 13 101 9 [1,0,5,0,2,0,8,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step57435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step57436⟩, True.intro⟩, step57437⟩, True.intro⟩, step57438⟩, True.intro⟩, step57439⟩, True.intro⟩, step57440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26155 : Forces 13 101 9 [1,0,5,0,2,0,0,8,6,0,4,3] [] Required := by
  refine priced 125 [(1,p 0x32629231482e99262911c831a3082),(7,p 0x32629231482e992628d1883162882),(1,p 0x32629231482a992628d1883162882),(3,p 0x326292314826890628d1883162882),(3,p 0x3cd18c50e1882)] ?_
  decide +kernel

theorem step26156 : Forces 13 101 9 [1,0,5,0,2,0,0,0,6,8,4,3] [] Required := by
  refine priced 4 [(1,p 0x9a278e628b14830e1882)] ?_
  decide +kernel

theorem step11912 : Forces 13 101 8 [1,0,5,0,2,0,0,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step26150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step26151⟩, True.intro⟩, step26152⟩, True.intro⟩, step26153⟩, step26154⟩, step26155⟩, True.intro⟩, step26156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5072 : Forces 13 101 7 [1,0,5,0,2,0,0,0,6,0,4,3] [] Required := by
  refine advance 10 12 ?_ step11912
  decide +kernel

theorem step5073 : Forces 13 101 7 [1,0,5,0,2,0,0,0,0,6,4,3] [] Required := by
  refine priced 4 [(1,p 0x2e9a278e628b14830e1882),(1,p 0x4210)] ?_
  decide +kernel

theorem step1862 : Forces 13 101 6 [1,0,0,5,2,0,0,0,0,0,4,3] [] Required := by
  refine collision 3 5 10 12 7 ?_
  decide +kernel

theorem step1863 : Forces 13 101 6 [1,0,0,0,2,5,0,0,0,0,4,3] [] Required := by
  refine collision 4 6 10 12 7 ?_
  decide +kernel

theorem step5074 : Forces 13 101 7 [1,0,0,0,2,0,5,0,0,0,4,3] [6] Required := by
  refine priced 18 [(1,p 0xcb2c92839320c51e5962882),(1,p 0xcb299283911cc51a4922082),(1,p 0xca6990838f18c51638e1882)] ?_
  decide +kernel

theorem step5075 : Forces 13 101 7 [1,6,0,0,2,0,5,0,0,0,4,3] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

end Pure13L101
