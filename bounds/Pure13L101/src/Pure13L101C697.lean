import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30947 : Forces 13 101 9 [1,0,0,6,0,4,0,0,0,7,2,3] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc4472905962882),(1,p 0x329a641cc3c62904922082),(1,p 0x269a239cc34529038e1882)] ?_
  decide +kernel

theorem step30948 : Forces 13 101 9 [1,8,0,6,0,4,0,0,0,7,2,3] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step30949 : Forces 13 101 9 [1,0,8,6,0,4,0,0,0,7,2,3] [] Required := by
  refine priced 10003 [(185,p 0x195d320e61e394818a3122082),(371,p 0x195d320e61e314818a3122082),(185,p 0x194d120e61e314818a3122082),(926,p 0x194d120e61a314814a3122082),(1666,p 0x2239ce)] ?_
  decide +kernel

theorem step30950 : Forces 13 101 9 [1,0,0,6,8,4,0,0,0,7,2,3] [] Required := by
  refine collision 4 6 9 12 12 ?_
  decide +kernel

theorem step30951 : Forces 13 101 9 [1,0,0,6,0,4,8,0,0,7,2,3] [] Required := by
  refine collision 5 7 9 12 12 ?_
  decide +kernel

theorem step120580 : Forces 13 101 11 [1,0,0,6,0,4,0,8,0,7,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step363639 : Forces 13 101 14 [1,10,0,6,0,4,0,8,0,7,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step411431 : Forces 13 101 15 [1,10,13,6,0,4,0,8,0,7,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step411432 : Forces 13 101 15 [1,10,13,6,14,4,0,8,0,7,2,3] [] Required := by
  refine collision 0 3 3 6 24 ?_
  decide +kernel

theorem step435520 : Forces 13 101 16 [1,10,13,6,0,4,14,8,0,7,2,3] [15] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step435521 : Forces 13 101 16 [1,10,13,6,15,4,14,8,0,7,2,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step435522 : Forces 13 101 16 [1,10,13,6,0,4,14,8,15,7,2,3] [] Required := by
  refine collision 0 3 8 11 24 ?_
  decide +kernel

theorem step411433 : Forces 13 101 15 [1,10,13,6,0,4,14,8,0,7,2,3] [] Required := by
  refine splitGap ?_ step435520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435521⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435522⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411434 : Forces 13 101 15 [1,10,13,6,0,4,0,8,14,7,2,3] [] Required := by
  refine collision 1 3 8 11 23 ?_
  decide +kernel

theorem step363640 : Forces 13 101 14 [1,10,13,6,0,4,0,8,0,7,2,3] [] Required := by
  refine splitGap ?_ step411431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411432⟩, True.intro⟩, step411433⟩, True.intro⟩, step411434⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411435 : Forces 13 101 15 [1,10,0,6,13,4,0,8,0,7,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step435523 : Forces 13 101 16 [1,10,14,6,13,4,0,8,0,7,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step435524 : Forces 13 101 16 [1,10,14,6,13,4,15,8,0,7,2,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step435525 : Forces 13 101 16 [1,10,14,6,13,4,0,8,15,7,2,3] [] Required := by
  refine collision 1 3 8 11 24 ?_
  decide +kernel

theorem step411436 : Forces 13 101 15 [1,10,14,6,13,4,0,8,0,7,2,3] [] Required := by
  refine splitGap ?_ step435523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435524⟩, True.intro⟩, step435525⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435526 : Forces 13 101 16 [1,10,0,6,13,4,14,8,0,7,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435527 : Forces 13 101 16 [1,10,15,6,13,4,14,8,0,7,2,3] [] Required := by
  refine collision 0 3 5 8 26 ?_
  decide +kernel

theorem step435528 : Forces 13 101 16 [1,10,0,6,13,4,14,8,15,7,2,3] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step411437 : Forces 13 101 15 [1,10,0,6,13,4,14,8,0,7,2,3] [] Required := by
  refine splitGap ?_ step435526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435527⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435528⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411438 : Forces 13 101 15 [1,10,0,6,13,4,0,8,14,7,2,3] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step363641 : Forces 13 101 14 [1,10,0,6,13,4,0,8,0,7,2,3] [] Required := by
  refine splitGap ?_ step411435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411436⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411437⟩, True.intro⟩, step411438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411439 : Forces 13 101 15 [1,10,0,6,0,4,13,8,0,7,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step411440 : Forces 13 101 15 [1,10,14,6,0,4,13,8,0,7,2,3] [] Required := by
  refine collision 0 3 5 8 25 ?_
  decide +kernel

theorem step435529 : Forces 13 101 16 [1,10,0,6,14,4,13,8,0,7,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435530 : Forces 13 101 16 [1,10,15,6,14,4,13,8,0,7,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step435531 : Forces 13 101 16 [1,10,0,6,14,4,13,8,15,7,2,3] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step411441 : Forces 13 101 15 [1,10,0,6,14,4,13,8,0,7,2,3] [] Required := by
  refine splitGap ?_ step435529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435531⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411442 : Forces 13 101 15 [1,10,0,6,0,4,13,8,14,7,2,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step363642 : Forces 13 101 14 [1,10,0,6,0,4,13,8,0,7,2,3] [] Required := by
  refine splitGap ?_ step411439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411440⟩, True.intro⟩, step411441⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363643 : Forces 13 101 14 [1,10,0,6,0,4,0,8,13,7,2,3] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step279998 : Forces 13 101 13 [1,10,0,6,0,4,0,8,0,7,2,3] [] Required := by
  refine splitGap ?_ step363639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363640⟩, True.intro⟩, step363641⟩, True.intro⟩, step363642⟩, True.intro⟩, step363643⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191971 : Forces 13 101 12 [1,10,0,6,0,4,0,8,0,7,2,3] [] Required := by
  refine advance 9 12 ?_ step279998
  decide +kernel

theorem step120581 : Forces 13 101 11 [1,10,0,6,0,4,0,8,0,7,2,3] [] Required := by
  refine advance 0 2 ?_ step191971
  decide +kernel

theorem step191972 : Forces 13 101 12 [1,0,10,6,0,4,0,8,0,7,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step191973 : Forces 13 101 12 [1,11,10,6,0,4,0,8,0,7,2,3] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step191974 : Forces 13 101 12 [1,0,10,6,11,4,0,8,0,7,2,3] [] Required := by
  refine priced 9999 [(385,p 0x3262504c939841ca1ce4162882),(384,p 0x32525044839841ca1ce4122082),(769,p 0x1925282241cc1ce5122082)] ?_
  decide +kernel

theorem step363644 : Forces 13 101 14 [1,0,10,6,0,4,11,8,0,7,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step363645 : Forces 13 101 14 [1,13,10,6,0,4,11,8,0,7,2,3] [] Required := by
  refine collision 1 3 5 8 23 ?_
  decide +kernel

theorem step363646 : Forces 13 101 14 [1,0,10,6,13,4,11,8,0,7,2,3] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step363647 : Forces 13 101 14 [1,0,10,6,0,4,11,8,13,7,2,3] [] Required := by
  refine priced 18 [(1,p 0x22394814a3162882),(1,p 0xf18a4122082),(1,p 0xd14a40e1882)] ?_
  decide +kernel

theorem step279999 : Forces 13 101 13 [1,0,10,6,0,4,11,8,0,7,2,3] [] Required := by
  refine splitGap ?_ step363644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step363645⟩, True.intro⟩, True.intro⟩, step363646⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363647⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191975 : Forces 13 101 12 [1,0,10,6,0,4,11,8,0,7,2,3] [] Required := by
  refine advance 9 12 ?_ step279999
  decide +kernel

theorem step191976 : Forces 13 101 12 [1,0,10,6,0,4,0,8,11,7,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step120582 : Forces 13 101 11 [1,0,10,6,0,4,0,8,0,7,2,3] [] Required := by
  refine splitGap ?_ step191972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step191973⟩, True.intro⟩, True.intro⟩, step191974⟩, True.intro⟩, step191975⟩, True.intro⟩, step191976⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120583 : Forces 13 101 11 [1,0,0,6,10,4,0,8,0,7,2,3] [] Required := by
  refine priced 9998 [(294,p 0xc98941320e61072883906962882),(588,p 0xc98941320e61072873906922082),(294,p 0x4a5244739848a1082),(1765,p 0x12948739c38a1082)] ?_
  decide +kernel

theorem step120584 : Forces 13 101 11 [1,0,0,6,0,4,10,8,0,7,2,3] [] Required := by
  refine priced 10 [(1,p 0xc98940949c4a4c4472906922082),(1,p 0x529438a1082),(1,p 0x38a1082)] ?_
  decide +kernel

theorem step120585 : Forces 13 101 11 [1,0,0,6,0,4,0,8,10,7,2,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step65573 : Forces 13 101 10 [1,0,0,6,0,4,0,8,0,7,2,3] [] Required := by
  refine splitGap ?_ step120580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120581⟩, step120582⟩, True.intro⟩, step120583⟩, True.intro⟩, step120584⟩, True.intro⟩, step120585⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30952 : Forces 13 101 9 [1,0,0,6,0,4,0,8,0,7,2,3] [] Required := by
  refine advance 9 11 ?_ step65573
  decide +kernel

theorem step30953 : Forces 13 101 9 [1,0,0,6,0,4,0,0,8,7,2,3] [] Required := by
  refine priced 10001 [(857,p 0xca641cc3c72905922082),(572,p 0x9a641cc3c62904922082),(285,p 0x89e39cc34629038a1082)] ?_
  decide +kernel

theorem step14119 : Forces 13 101 8 [1,0,0,6,0,4,0,0,0,7,2,3] [] Required := by
  refine splitGap ?_ step30947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30948⟩, step30949⟩, True.intro⟩, step30950⟩, True.intro⟩, step30951⟩, step30952⟩, step30953⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14120 : Forces 13 101 8 [1,0,0,0,6,4,0,0,0,0,2,3] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc20e51e5962882),(1,p 0xcb29a641cc1ce51a4922082),(1,p 0x6534d11ce61638e1882)] ?_
  decide +kernel

theorem step65574 : Forces 13 101 10 [1,7,0,0,6,4,0,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step191977 : Forces 13 101 12 [1,7,9,0,6,4,0,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32cb2992730839478a41852082902),(1,p 0x32ca6990730739468841842082102),(1,p 0x194d34473982908)] ?_
  decide +kernel

theorem step191978 : Forces 13 101 12 [1,7,9,11,6,4,0,0,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step280000 : Forces 13 101 13 [1,7,9,0,6,4,11,0,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19659250712830841478a41852082902),(1,p 0xcb2992838841868841842082102),(1,p 0x6534c841c2908)] ?_
  decide +kernel

theorem step280001 : Forces 13 101 13 [1,7,9,12,6,4,11,0,0,0,2,3] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step363648 : Forces 13 101 14 [1,7,9,0,6,4,11,12,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step363649 : Forces 13 101 14 [1,7,9,13,6,4,11,12,0,0,2,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step411443 : Forces 13 101 15 [1,7,9,0,6,4,11,12,13,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411444 : Forces 13 101 15 [1,7,9,14,6,4,11,12,13,0,2,3] [] Required := by
  refine collision 1 5 6 9 36 ?_
  decide +kernel

theorem step411445 : Forces 13 101 15 [1,7,9,0,6,4,11,12,13,14,2,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step363650 : Forces 13 101 14 [1,7,9,0,6,4,11,12,13,0,2,3] [] Required := by
  refine splitGap ?_ step411443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411444⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363651 : Forces 13 101 14 [1,7,9,0,6,4,11,12,0,13,2,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step280002 : Forces 13 101 13 [1,7,9,0,6,4,11,12,0,0,2,3] [] Required := by
  refine splitGap ?_ step363648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363649⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363650⟩, step363651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363652 : Forces 13 101 14 [1,7,9,0,6,4,11,0,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step363653 : Forces 13 101 14 [1,7,9,13,6,4,11,0,12,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step411446 : Forces 13 101 15 [1,7,9,0,6,4,11,13,12,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411447 : Forces 13 101 15 [1,7,9,14,6,4,11,13,12,0,2,3] [] Required := by
  refine collision 1 5 6 9 36 ?_
  decide +kernel

theorem step411448 : Forces 13 101 15 [1,7,9,0,6,4,11,13,12,14,2,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step363654 : Forces 13 101 14 [1,7,9,0,6,4,11,13,12,0,2,3] [] Required := by
  refine splitGap ?_ step411446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363655 : Forces 13 101 14 [1,7,9,0,6,4,11,0,12,13,2,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step280003 : Forces 13 101 13 [1,7,9,0,6,4,11,0,12,0,2,3] [] Required := by
  refine splitGap ?_ step363652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363653⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363654⟩, True.intro⟩, step363655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280004 : Forces 13 101 13 [1,7,9,0,6,4,11,0,0,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step191979 : Forces 13 101 12 [1,7,9,0,6,4,11,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step280000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step280001⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280002⟩, step280003⟩, step280004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280005 : Forces 13 101 13 [1,7,9,0,6,4,0,11,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step280006 : Forces 13 101 13 [1,7,9,12,6,4,0,11,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step280007 : Forces 13 101 13 [1,7,9,0,6,4,12,11,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step363656 : Forces 13 101 14 [1,7,9,0,6,4,0,11,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step363657 : Forces 13 101 14 [1,7,9,13,6,4,0,11,12,0,2,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step363658 : Forces 13 101 14 [1,7,9,0,6,4,13,11,12,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step363659 : Forces 13 101 14 [1,7,9,0,6,4,0,11,12,13,2,3] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step280008 : Forces 13 101 13 [1,7,9,0,6,4,0,11,12,0,2,3] [] Required := by
  refine splitGap ?_ step363656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363657⟩, True.intro⟩, True.intro⟩, step363658⟩, True.intro⟩, True.intro⟩, step363659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280009 : Forces 13 101 13 [1,7,9,0,6,4,0,11,0,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step191980 : Forces 13 101 12 [1,7,9,0,6,4,0,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step280005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step280006⟩, True.intro⟩, True.intro⟩, step280007⟩, True.intro⟩, step280008⟩, step280009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280010 : Forces 13 101 13 [1,7,9,0,6,4,0,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step280011 : Forces 13 101 13 [1,7,9,12,6,4,0,0,11,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step280012 : Forces 13 101 13 [1,7,9,0,6,4,12,0,11,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step363660 : Forces 13 101 14 [1,7,9,0,6,4,0,12,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step363661 : Forces 13 101 14 [1,7,9,13,6,4,0,12,11,0,2,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step363662 : Forces 13 101 14 [1,7,9,0,6,4,13,12,11,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step363663 : Forces 13 101 14 [1,7,9,0,6,4,0,12,11,13,2,3] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step280013 : Forces 13 101 13 [1,7,9,0,6,4,0,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step363660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363661⟩, True.intro⟩, True.intro⟩, step363662⟩, True.intro⟩, True.intro⟩, step363663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280014 : Forces 13 101 13 [1,7,9,0,6,4,0,0,11,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step191981 : Forces 13 101 12 [1,7,9,0,6,4,0,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step280010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step280011⟩, True.intro⟩, True.intro⟩, step280012⟩, step280013⟩, True.intro⟩, step280014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191982 : Forces 13 101 12 [1,7,9,0,6,4,0,0,0,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step120586 : Forces 13 101 11 [1,7,9,0,6,4,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step191977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step191978⟩, True.intro⟩, True.intro⟩, step191979⟩, step191980⟩, step191981⟩, step191982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65575 : Forces 13 101 10 [1,7,9,0,6,4,0,0,0,0,2,3] [] Required := by
  refine advance 4 6 ?_ step120586
  decide +kernel

theorem step191983 : Forces 13 101 12 [1,7,0,9,6,4,0,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step191984 : Forces 13 101 12 [1,7,11,9,6,4,0,0,0,0,2,3] [] Required := by
  refine collision 0 3 3 6 19 ?_
  decide +kernel

theorem step191985 : Forces 13 101 12 [1,7,0,9,6,4,11,0,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step191986 : Forces 13 101 12 [1,7,0,9,6,4,0,11,0,0,2,3] [] Required := by
  refine priced 10003 [(370,p 0x1964c4a0992730939441c834618830c2),(371,p 0x1964c4a0992730839441c834618830c2),(1111,p 0x324a523c739818c6)] ?_
  decide +kernel

theorem step280015 : Forces 13 101 13 [1,7,0,9,6,4,0,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step280016 : Forces 13 101 13 [1,7,12,9,6,4,0,0,11,0,2,3] [] Required := by
  refine collision 1 3 3 6 19 ?_
  decide +kernel

theorem step280017 : Forces 13 101 13 [1,7,0,9,6,4,12,0,11,0,2,3] [] Required := by
  refine priced 10004 [(667,p 0xc98a499250712830941442083c618830c2),(1333,p 0x18a50842018c6)] ?_
  decide +kernel

theorem step363664 : Forces 13 101 14 [1,7,0,9,6,4,0,12,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step363665 : Forces 13 101 14 [1,7,13,9,6,4,0,12,11,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step363666 : Forces 13 101 14 [1,7,0,9,6,4,13,12,11,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step363667 : Forces 13 101 14 [1,7,0,9,6,4,0,12,11,13,2,3] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step280018 : Forces 13 101 13 [1,7,0,9,6,4,0,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step363664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363665⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363666⟩, True.intro⟩, True.intro⟩, step363667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280019 : Forces 13 101 13 [1,7,0,9,6,4,0,0,11,12,2,3] [] Required := by
  refine priced 10004 [(667,p 0x32992730839439c834618830c2),(2000,p 0x113c739818c6)] ?_
  decide +kernel

theorem step191987 : Forces 13 101 12 [1,7,0,9,6,4,0,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step280015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280016⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280017⟩, step280018⟩, True.intro⟩, step280019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191988 : Forces 13 101 12 [1,7,0,9,6,4,0,0,0,11,2,3] [] Required := by
  refine priced 9998 [(588,p 0xcae890730839439c834618830c2),(2941,p 0x4d13c739818c6)] ?_
  decide +kernel

theorem step120587 : Forces 13 101 11 [1,7,0,9,6,4,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step191983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191984⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191985⟩, step191986⟩, step191987⟩, step191988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65576 : Forces 13 101 10 [1,7,0,9,6,4,0,0,0,0,2,3] [] Required := by
  refine advance 4 6 ?_ step120587
  decide +kernel

theorem step191989 : Forces 13 101 12 [1,7,0,0,6,4,9,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step191990 : Forces 13 101 12 [1,7,11,0,6,4,9,0,0,0,2,3] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step191991 : Forces 13 101 12 [1,7,0,11,6,4,9,0,0,0,2,3] [] Required := by
  refine priced 9998 [(588,p 0x19659250712830941442083c618830c2),(2353,p 0x174c842018c6),(588,p 0x264210)] ?_
  decide +kernel

theorem step191992 : Forces 13 101 12 [1,7,0,0,6,4,9,11,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0x32992940d1c318818c2)] ?_
  decide +kernel

theorem step280020 : Forces 13 101 13 [1,7,0,0,6,4,9,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step280021 : Forces 13 101 13 [1,7,12,0,6,4,9,0,11,0,2,3] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step411449 : Forces 13 101 15 [1,7,0,12,6,4,9,0,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step411450 : Forces 13 101 15 [1,7,14,12,6,4,9,0,11,0,2,3] [] Required := by
  refine collision 0 3 3 6 22 ?_
  decide +kernel

theorem step435532 : Forces 13 101 16 [1,7,0,12,6,4,9,14,11,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step435533 : Forces 13 101 16 [1,7,15,12,6,4,9,14,11,0,2,3] [] Required := by
  refine collision 1 4 6 9 34 ?_
  decide +kernel

theorem step435534 : Forces 13 101 16 [1,7,0,12,6,4,9,14,11,15,2,3] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step411451 : Forces 13 101 15 [1,7,0,12,6,4,9,14,11,0,2,3] [] Required := by
  refine splitGap ?_ step435532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435533⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411452 : Forces 13 101 15 [1,7,0,12,6,4,9,0,11,14,2,3] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step363668 : Forces 13 101 14 [1,7,0,12,6,4,9,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step411449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411450⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411451⟩, True.intro⟩, step411452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280022 : Forces 13 101 13 [1,7,0,12,6,4,9,0,11,0,2,3] [] Required := by
  refine advance 5 7 ?_ step363668
  decide +kernel

theorem step411453 : Forces 13 101 15 [1,7,0,0,6,4,9,12,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step411454 : Forces 13 101 15 [1,7,14,0,6,4,9,12,11,0,2,3] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step435535 : Forces 13 101 16 [1,7,0,14,6,4,9,12,11,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step435536 : Forces 13 101 16 [1,7,15,14,6,4,9,12,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 23 ?_
  decide +kernel

theorem step435537 : Forces 13 101 16 [1,7,0,14,6,4,9,12,11,15,2,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step411455 : Forces 13 101 15 [1,7,0,14,6,4,9,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step435535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435536⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411456 : Forces 13 101 15 [1,7,0,0,6,4,9,12,11,14,2,3] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step363669 : Forces 13 101 14 [1,7,0,0,6,4,9,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step411453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411454⟩, step411455⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280023 : Forces 13 101 13 [1,7,0,0,6,4,9,12,11,0,2,3] [] Required := by
  refine advance 5 7 ?_ step363669
  decide +kernel

theorem step280024 : Forces 13 101 13 [1,7,0,0,6,4,9,0,11,12,2,3] [] Required := by
  refine priced 4 [(1,p 0x990838b1c318818c2),(1,p 0x21081618c6)] ?_
  decide +kernel

theorem step191993 : Forces 13 101 12 [1,7,0,0,6,4,9,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step280020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280021⟩, step280022⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280023⟩, True.intro⟩, step280024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191994 : Forces 13 101 12 [1,7,0,0,6,4,9,0,0,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step120588 : Forces 13 101 11 [1,7,0,0,6,4,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step191989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191990⟩, step191991⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191992⟩, step191993⟩, step191994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65577 : Forces 13 101 10 [1,7,0,0,6,4,9,0,0,0,2,3] [] Required := by
  refine advance 4 6 ?_ step120588
  decide +kernel

theorem step191995 : Forces 13 101 12 [1,7,0,0,6,4,0,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step280025 : Forces 13 101 13 [1,7,11,0,6,4,0,9,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step280026 : Forces 13 101 13 [1,7,11,12,6,4,0,9,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step363670 : Forces 13 101 14 [1,7,11,0,6,4,12,9,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step363671 : Forces 13 101 14 [1,7,11,13,6,4,12,9,0,0,2,3] [] Required := by
  refine collision 1 4 4 8 31 ?_
  decide +kernel

theorem step363672 : Forces 13 101 14 [1,7,11,0,6,4,12,9,13,0,2,3] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step363673 : Forces 13 101 14 [1,7,11,0,6,4,12,9,0,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step280027 : Forces 13 101 13 [1,7,11,0,6,4,12,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step363670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363671⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363672⟩, step363673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363674 : Forces 13 101 14 [1,7,11,0,6,4,0,9,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step363675 : Forces 13 101 14 [1,7,11,13,6,4,0,9,12,0,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step411457 : Forces 13 101 15 [1,7,11,0,6,4,13,9,12,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411458 : Forces 13 101 15 [1,7,11,14,6,4,13,9,12,0,2,3] [] Required := by
  refine collision 1 5 5 9 38 ?_
  decide +kernel

theorem step411459 : Forces 13 101 15 [1,7,11,0,6,4,13,9,12,14,2,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step363676 : Forces 13 101 14 [1,7,11,0,6,4,13,9,12,0,2,3] [] Required := by
  refine splitGap ?_ step411457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411458⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363677 : Forces 13 101 14 [1,7,11,0,6,4,0,9,12,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step280028 : Forces 13 101 13 [1,7,11,0,6,4,0,9,12,0,2,3] [] Required := by
  refine splitGap ?_ step363674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363675⟩, True.intro⟩, True.intro⟩, step363676⟩, True.intro⟩, True.intro⟩, step363677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363678 : Forces 13 101 14 [1,7,11,0,6,4,0,9,0,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step363679 : Forces 13 101 14 [1,7,11,13,6,4,0,9,0,12,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step363680 : Forces 13 101 14 [1,7,11,0,6,4,13,9,0,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step435538 : Forces 13 101 16 [1,7,11,0,6,4,0,9,13,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step435539 : Forces 13 101 16 [1,7,11,15,6,4,0,9,13,12,2,3] [] Required := by
  refine collision 3 6 8 10 25 ?_
  decide +kernel

theorem step435540 : Forces 13 101 16 [1,7,11,0,6,4,15,9,13,12,2,3] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step411460 : Forces 13 101 15 [1,7,11,0,6,4,0,9,13,12,2,3] [] Required := by
  refine splitGap ?_ step435538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step435539⟩, True.intro⟩, True.intro⟩, step435540⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363681 : Forces 13 101 14 [1,7,11,0,6,4,0,9,13,12,2,3] [] Required := by
  refine advance 9 11 ?_ step411460
  decide +kernel

theorem step280029 : Forces 13 101 13 [1,7,11,0,6,4,0,9,0,12,2,3] [] Required := by
  refine splitGap ?_ step363678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363679⟩, True.intro⟩, True.intro⟩, step363680⟩, True.intro⟩, step363681⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191996 : Forces 13 101 12 [1,7,11,0,6,4,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step280025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step280026⟩, True.intro⟩, True.intro⟩, step280027⟩, True.intro⟩, step280028⟩, step280029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280030 : Forces 13 101 13 [1,7,0,11,6,4,0,9,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step280031 : Forces 13 101 13 [1,7,12,11,6,4,0,9,0,0,2,3] [] Required := by
  refine priced 9999 [(833,p 0x1964c4a0992730839439c8),(834,p 0x65325282239cc)] ?_
  decide +kernel

theorem step280032 : Forces 13 101 13 [1,7,0,11,6,4,12,9,0,0,2,3] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step280033 : Forces 13 101 13 [1,7,0,11,6,4,0,9,12,0,2,3] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step280034 : Forces 13 101 13 [1,7,0,11,6,4,0,9,0,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step191997 : Forces 13 101 12 [1,7,0,11,6,4,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step280030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280031⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280032⟩, True.intro⟩, step280033⟩, step280034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280035 : Forces 13 101 13 [1,7,0,0,6,4,11,9,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step280036 : Forces 13 101 13 [1,7,12,0,6,4,11,9,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step363682 : Forces 13 101 14 [1,7,0,12,6,4,11,9,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step363683 : Forces 13 101 14 [1,7,13,12,6,4,11,9,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step363684 : Forces 13 101 14 [1,7,0,12,6,4,11,9,13,0,2,3] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step363685 : Forces 13 101 14 [1,7,0,12,6,4,11,9,0,13,2,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step280037 : Forces 13 101 13 [1,7,0,12,6,4,11,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step363682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363683⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363684⟩, step363685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280038 : Forces 13 101 13 [1,7,0,0,6,4,11,9,12,0,2,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step280039 : Forces 13 101 13 [1,7,0,0,6,4,11,9,0,12,2,3] [] Required := by
  refine priced 1 [(1,p 0x25291218c6)] ?_
  decide +kernel

theorem step191998 : Forces 13 101 12 [1,7,0,0,6,4,11,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step280035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280036⟩, step280037⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280038⟩, step280039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280040 : Forces 13 101 13 [1,7,0,0,6,4,0,9,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step280041 : Forces 13 101 13 [1,7,12,0,6,4,0,9,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step363686 : Forces 13 101 14 [1,7,0,12,6,4,0,9,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step363687 : Forces 13 101 14 [1,7,13,12,6,4,0,9,11,0,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step363688 : Forces 13 101 14 [1,7,0,12,6,4,13,9,11,0,2,3] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step363689 : Forces 13 101 14 [1,7,0,12,6,4,0,9,11,13,2,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step280042 : Forces 13 101 13 [1,7,0,12,6,4,0,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step363686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363687⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363688⟩, True.intro⟩, True.intro⟩, step363689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363690 : Forces 13 101 14 [1,7,0,0,6,4,12,9,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step363691 : Forces 13 101 14 [1,7,13,0,6,4,12,9,11,0,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step411461 : Forces 13 101 15 [1,7,0,13,6,4,12,9,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411462 : Forces 13 101 15 [1,7,14,13,6,4,12,9,11,0,2,3] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step411463 : Forces 13 101 15 [1,7,0,13,6,4,12,9,11,14,2,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step363692 : Forces 13 101 14 [1,7,0,13,6,4,12,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step411461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411462⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363693 : Forces 13 101 14 [1,7,0,0,6,4,12,9,11,13,2,3] [] Required := by
  refine priced 3 [(1,p 0xd1c318818c2)] ?_
  decide +kernel

theorem step280043 : Forces 13 101 13 [1,7,0,0,6,4,12,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step363690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363691⟩, step363692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363694 : Forces 13 101 14 [1,7,0,0,6,4,0,9,11,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step363695 : Forces 13 101 14 [1,7,13,0,6,4,0,9,11,12,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step363696 : Forces 13 101 14 [1,7,0,13,6,4,0,9,11,12,2,3] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step363697 : Forces 13 101 14 [1,7,0,0,6,4,13,9,11,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step280044 : Forces 13 101 13 [1,7,0,0,6,4,0,9,11,12,2,3] [] Required := by
  refine splitGap ?_ step363694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363695⟩, step363696⟩, True.intro⟩, True.intro⟩, step363697⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191999 : Forces 13 101 12 [1,7,0,0,6,4,0,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step280040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280041⟩, step280042⟩, True.intro⟩, True.intro⟩, step280043⟩, True.intro⟩, True.intro⟩, step280044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192000 : Forces 13 101 12 [1,7,0,0,6,4,0,9,0,11,2,3] [] Required := by
  refine priced 1 [(1,p 0x4a521ce71218c6)] ?_
  decide +kernel

theorem step120589 : Forces 13 101 11 [1,7,0,0,6,4,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step191995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191996⟩, step191997⟩, True.intro⟩, True.intro⟩, step191998⟩, True.intro⟩, step191999⟩, step192000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65578 : Forces 13 101 10 [1,7,0,0,6,4,0,9,0,0,2,3] [] Required := by
  refine advance 4 6 ?_ step120589
  decide +kernel

theorem step192001 : Forces 13 101 12 [1,7,0,0,6,4,0,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step280045 : Forces 13 101 13 [1,7,11,0,6,4,0,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step280046 : Forces 13 101 13 [1,7,11,12,6,4,0,0,9,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step363698 : Forces 13 101 14 [1,7,11,0,6,4,12,0,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step363699 : Forces 13 101 14 [1,7,11,13,6,4,12,0,9,0,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step363700 : Forces 13 101 14 [1,7,11,0,6,4,12,13,9,0,2,3] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step363701 : Forces 13 101 14 [1,7,11,0,6,4,12,0,9,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step280047 : Forces 13 101 13 [1,7,11,0,6,4,12,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step363698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363699⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363700⟩, True.intro⟩, step363701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363702 : Forces 13 101 14 [1,7,11,0,6,4,0,12,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step363703 : Forces 13 101 14 [1,7,11,13,6,4,0,12,9,0,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step411464 : Forces 13 101 15 [1,7,11,0,6,4,13,12,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411465 : Forces 13 101 15 [1,7,11,14,6,4,13,12,9,0,2,3] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step411466 : Forces 13 101 15 [1,7,11,0,6,4,13,12,9,14,2,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step363704 : Forces 13 101 14 [1,7,11,0,6,4,13,12,9,0,2,3] [] Required := by
  refine splitGap ?_ step411464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411465⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363705 : Forces 13 101 14 [1,7,11,0,6,4,0,12,9,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step280048 : Forces 13 101 13 [1,7,11,0,6,4,0,12,9,0,2,3] [] Required := by
  refine splitGap ?_ step363702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363703⟩, True.intro⟩, True.intro⟩, step363704⟩, True.intro⟩, True.intro⟩, step363705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280049 : Forces 13 101 13 [1,7,11,0,6,4,0,0,9,12,2,3] [] Required := by
  refine priced 4 [(1,p 0x9a239cc1ce51a2106)] ?_
  decide +kernel

theorem step192002 : Forces 13 101 12 [1,7,11,0,6,4,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step280045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step280046⟩, True.intro⟩, True.intro⟩, step280047⟩, step280048⟩, True.intro⟩, step280049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280050 : Forces 13 101 13 [1,7,0,11,6,4,0,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step280051 : Forces 13 101 13 [1,7,12,11,6,4,0,0,9,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x19314932992730839439c8),(666,p 0xc98a4934c839839ca)] ?_
  decide +kernel

theorem step363706 : Forces 13 101 14 [1,7,0,11,6,4,12,0,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step363707 : Forces 13 101 14 [1,7,13,11,6,4,12,0,9,0,2,3] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step363708 : Forces 13 101 14 [1,7,0,11,6,4,12,13,9,0,2,3] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step363709 : Forces 13 101 14 [1,7,0,11,6,4,12,0,9,13,2,3] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step280052 : Forces 13 101 13 [1,7,0,11,6,4,12,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step363706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363707⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363708⟩, True.intro⟩, step363709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280053 : Forces 13 101 13 [1,7,0,11,6,4,0,12,9,0,2,3] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step280054 : Forces 13 101 13 [1,7,0,11,6,4,0,0,9,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step192003 : Forces 13 101 12 [1,7,0,11,6,4,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step280050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280051⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280052⟩, step280053⟩, True.intro⟩, step280054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280055 : Forces 13 101 13 [1,7,0,0,6,4,11,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step363710 : Forces 13 101 14 [1,7,12,0,6,4,11,0,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step363711 : Forces 13 101 14 [1,7,12,13,6,4,11,0,9,0,2,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step411467 : Forces 13 101 15 [1,7,12,0,6,4,11,13,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411468 : Forces 13 101 15 [1,7,12,14,6,4,11,13,9,0,2,3] [] Required := by
  refine collision 1 4 6 9 33 ?_
  decide +kernel

theorem step411469 : Forces 13 101 15 [1,7,12,0,6,4,11,13,9,14,2,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step363712 : Forces 13 101 14 [1,7,12,0,6,4,11,13,9,0,2,3] [] Required := by
  refine splitGap ?_ step411467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411468⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363713 : Forces 13 101 14 [1,7,12,0,6,4,11,0,9,13,2,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step280056 : Forces 13 101 13 [1,7,12,0,6,4,11,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step363710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363711⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363712⟩, True.intro⟩, step363713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363714 : Forces 13 101 14 [1,7,0,12,6,4,11,0,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step363715 : Forces 13 101 14 [1,7,13,12,6,4,11,0,9,0,2,3] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step363716 : Forces 13 101 14 [1,7,0,12,6,4,11,13,9,0,2,3] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step363717 : Forces 13 101 14 [1,7,0,12,6,4,11,0,9,13,2,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step280057 : Forces 13 101 13 [1,7,0,12,6,4,11,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step363714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363715⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363716⟩, True.intro⟩, step363717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280058 : Forces 13 101 13 [1,7,0,0,6,4,11,12,9,0,2,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step280059 : Forces 13 101 13 [1,7,0,0,6,4,11,0,9,12,2,3] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step192004 : Forces 13 101 12 [1,7,0,0,6,4,11,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step280055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280056⟩, step280057⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280058⟩, True.intro⟩, step280059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280060 : Forces 13 101 13 [1,7,0,0,6,4,0,11,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step280061 : Forces 13 101 13 [1,7,12,0,6,4,0,11,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step363718 : Forces 13 101 14 [1,7,0,12,6,4,0,11,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step363719 : Forces 13 101 14 [1,7,13,12,6,4,0,11,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step411470 : Forces 13 101 15 [1,7,0,12,6,4,13,11,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411471 : Forces 13 101 15 [1,7,14,12,6,4,13,11,9,0,2,3] [] Required := by
  refine collision 1 4 6 9 33 ?_
  decide +kernel

theorem step411472 : Forces 13 101 15 [1,7,0,12,6,4,13,11,9,14,2,3] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step363720 : Forces 13 101 14 [1,7,0,12,6,4,13,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step411470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411471⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363721 : Forces 13 101 14 [1,7,0,12,6,4,0,11,9,13,2,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step280062 : Forces 13 101 13 [1,7,0,12,6,4,0,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step363718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363719⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363720⟩, True.intro⟩, True.intro⟩, step363721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363722 : Forces 13 101 14 [1,7,0,0,6,4,12,11,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step363723 : Forces 13 101 14 [1,7,13,0,6,4,12,11,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step363724 : Forces 13 101 14 [1,7,0,13,6,4,12,11,9,0,2,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step363725 : Forces 13 101 14 [1,7,0,0,6,4,12,11,9,13,2,3] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step280063 : Forces 13 101 13 [1,7,0,0,6,4,12,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step363722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363723⟩, step363724⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363726 : Forces 13 101 14 [1,7,0,0,6,4,0,11,9,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step363727 : Forces 13 101 14 [1,7,13,0,6,4,0,11,9,12,2,3] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step363728 : Forces 13 101 14 [1,7,0,13,6,4,0,11,9,12,2,3] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step363729 : Forces 13 101 14 [1,7,0,0,6,4,13,11,9,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step280064 : Forces 13 101 13 [1,7,0,0,6,4,0,11,9,12,2,3] [] Required := by
  refine splitGap ?_ step363726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363727⟩, step363728⟩, True.intro⟩, True.intro⟩, step363729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192005 : Forces 13 101 12 [1,7,0,0,6,4,0,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step280060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280061⟩, step280062⟩, True.intro⟩, True.intro⟩, step280063⟩, True.intro⟩, True.intro⟩, step280064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192006 : Forces 13 101 12 [1,7,0,0,6,4,0,0,9,11,2,3] [] Required := by
  refine priced 4 [(1,p 0x5511ce60e728d24318818c2)] ?_
  decide +kernel

theorem step120590 : Forces 13 101 11 [1,7,0,0,6,4,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step192001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192002⟩, step192003⟩, True.intro⟩, True.intro⟩, step192004⟩, step192005⟩, True.intro⟩, step192006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65579 : Forces 13 101 10 [1,7,0,0,6,4,0,0,9,0,2,3] [] Required := by
  refine advance 4 6 ?_ step120590
  decide +kernel

theorem step65580 : Forces 13 101 10 [1,7,0,0,6,4,0,0,0,9,2,3] [] Required := by
  refine priced 2 [(1,p 0x4d11ce71618c6),(1,p 0x1344739c18c6)] ?_
  decide +kernel

theorem step30954 : Forces 13 101 9 [1,7,0,0,6,4,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step65574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65575⟩, step65576⟩, True.intro⟩, True.intro⟩, step65577⟩, step65578⟩, step65579⟩, step65580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14121 : Forces 13 101 8 [1,7,0,0,6,4,0,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step30954
  decide +kernel

end Pure13L101
