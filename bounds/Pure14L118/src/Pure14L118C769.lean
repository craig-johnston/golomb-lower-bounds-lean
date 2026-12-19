import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37660 : Forces 14 118 11 [1,7,0,4,0,6,0,0,0,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5d524e622394834518828c2),(2,p 0x6d555320e61e314824418820c2),(2,p 0x154d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step37661 : Forces 14 118 11 [1,7,10,4,0,6,0,0,0,0,9,3,2] [] Required := by
  refine collision 2 4 10 13 14 ?_
  decide +kernel

theorem step37662 : Forces 14 118 11 [1,7,0,4,10,6,0,0,0,0,9,3,2] [] Required := by
  refine collision 3 5 10 13 14 ?_
  decide +kernel

theorem step37663 : Forces 14 118 11 [1,7,0,4,0,6,10,0,0,0,9,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x36ba64a0e21061e394824418820c2),(1666,p 0x264210)] ?_
  decide +kernel

theorem step70960 : Forces 14 118 12 [1,7,0,4,0,6,0,10,0,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step70961 : Forces 14 118 12 [1,7,11,4,0,6,0,10,0,0,9,3,2] [] Required := by
  refine priced 10001 [(833,p 0x36b94941320e61a3148),(834,p 0x36a92941320e61a3148),(1666,p 0x12948739c294a),(1667,p 0x294a)] ?_
  decide +kernel

theorem step70962 : Forces 14 118 12 [1,7,0,4,11,6,0,10,0,0,9,3,2] [] Required := by
  refine priced 9998 [(833,p 0x1b6ca4a0990730839439c834618830c2),(2500,p 0x5494a439ce),(834,p 0x94a439ce)] ?_
  decide +kernel

theorem step70963 : Forces 14 118 12 [1,7,0,4,0,6,11,10,0,0,9,3,2] [] Required := by
  refine priced 10000 [(526,p 0x1b6ca4a04a4e25262239482c418820c2),(1053,p 0xdaa4a5025271e314824418820c2),(526,p 0x94a4294a),(527,p 0x4a52)] ?_
  decide +kernel

theorem step152504 : Forces 14 118 14 [1,7,0,4,0,6,0,10,11,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step152505 : Forces 14 118 14 [1,7,13,4,0,6,0,10,11,0,9,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step152506 : Forces 14 118 14 [1,7,0,4,13,6,0,10,11,0,9,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9aa48b520992730839441c834518828c2)] ?_
  decide +kernel

theorem step178556 : Forces 14 118 16 [1,7,0,4,0,6,13,10,11,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step178557 : Forces 14 118 16 [1,7,15,4,0,6,13,10,11,0,9,3,2] [] Required := by
  refine collision 0 3 6 8 23 ?_
  decide +kernel

theorem step178558 : Forces 14 118 16 [1,7,0,4,15,6,13,10,11,0,9,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step178559 : Forces 14 118 16 [1,7,0,4,0,6,13,10,11,15,9,3,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step169546 : Forces 14 118 15 [1,7,0,4,0,6,13,10,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step178556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178557⟩, True.intro⟩, step178558⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178559⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152507 : Forces 14 118 14 [1,7,0,4,0,6,13,10,11,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step169546
  decide +kernel

theorem step152508 : Forces 14 118 14 [1,7,0,4,0,6,0,10,11,13,9,3,2] [] Required := by
  refine priced 10001 [(417,p 0x1524e622414834518828c2),(416,p 0x1324e61e39482c418820c2),(417,p 0x1320e61a31482c418820c2)] ?_
  decide +kernel

theorem step117692 : Forces 14 118 13 [1,7,0,4,0,6,0,10,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step152504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152505⟩, True.intro⟩, step152506⟩, True.intro⟩, step152507⟩, True.intro⟩, True.intro⟩, step152508⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70964 : Forces 14 118 12 [1,7,0,4,0,6,0,10,11,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step117692
  decide +kernel

theorem step70965 : Forces 14 118 12 [1,7,0,4,0,6,0,10,0,11,9,3,2] [] Required := by
  refine priced 16 [(1,p 0xd9a941524e622414834518828c2),(1,p 0xa92941120e61a314824418820c2)] ?_
  decide +kernel

theorem step37664 : Forces 14 118 11 [1,7,0,4,0,6,0,10,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step70960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70961⟩, True.intro⟩, step70962⟩, True.intro⟩, step70963⟩, True.intro⟩, step70964⟩, step70965⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70966 : Forces 14 118 12 [1,7,0,4,0,6,0,0,10,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step70967 : Forces 14 118 12 [1,7,11,4,0,6,0,0,10,0,9,3,2] [] Required := by
  refine priced 9999 [(312,p 0x1b35492a992730f1ca40c51852882942),(625,p 0x6cd524aa649cc3c62902946),(782,p 0x2a52924d31ce61a3148)] ?_
  decide +kernel

theorem step70968 : Forces 14 118 12 [1,7,0,4,11,6,0,0,10,0,9,3,2] [] Required := by
  refine priced 20 [(1,p 0x1b35492ea92730839439c834518828c2),(1,p 0x1b35492a992730839439c834518828c2),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step70969 : Forces 14 118 12 [1,7,0,4,0,6,11,0,10,0,9,3,2] [] Required := by
  refine priced 10000 [(435,p 0x1b35492a4a0e250622394834518828c2),(435,p 0x1b35492a4a0e25061e39482c418820c2),(434,p 0x1b2949264a0e21061e314824418820c2),(1305,p 0x4210)] ?_
  decide +kernel

theorem step152509 : Forces 14 118 14 [1,7,0,4,0,6,0,11,10,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step152510 : Forces 14 118 14 [1,7,13,4,0,6,0,11,10,0,9,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step152511 : Forces 14 118 14 [1,7,0,4,13,6,0,11,10,0,9,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9aa48b520992730839441c834518828c2)] ?_
  decide +kernel

theorem step178560 : Forces 14 118 16 [1,7,0,4,0,6,13,11,10,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step178561 : Forces 14 118 16 [1,7,15,4,0,6,13,11,10,0,9,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step178562 : Forces 14 118 16 [1,7,0,4,15,6,13,11,10,0,9,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step178563 : Forces 14 118 16 [1,7,0,4,0,6,13,11,10,15,9,3,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step169547 : Forces 14 118 15 [1,7,0,4,0,6,13,11,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step178560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178561⟩, True.intro⟩, step178562⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178563⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152512 : Forces 14 118 14 [1,7,0,4,0,6,13,11,10,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step169547
  decide +kernel

theorem step152513 : Forces 14 118 14 [1,7,0,4,0,6,0,11,10,13,9,3,2] [] Required := by
  refine priced 10001 [(417,p 0x1524e622414834518828c2),(416,p 0x1324e61e39482c418820c2),(417,p 0x1320e61a31482c418820c2)] ?_
  decide +kernel

theorem step117693 : Forces 14 118 13 [1,7,0,4,0,6,0,11,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step152509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152510⟩, True.intro⟩, step152511⟩, True.intro⟩, step152512⟩, True.intro⟩, True.intro⟩, step152513⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70970 : Forces 14 118 12 [1,7,0,4,0,6,0,11,10,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step117693
  decide +kernel

theorem step70971 : Forces 14 118 12 [1,7,0,4,0,6,0,0,10,11,9,3,2] [] Required := by
  refine priced 10001 [(417,p 0x65524e622414834518828c2),(416,p 0x55324e61e39482c418820c2),(417,p 0x4d320e61a31482c418820c2)] ?_
  decide +kernel

theorem step37665 : Forces 14 118 11 [1,7,0,4,0,6,0,0,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step70966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70967⟩, True.intro⟩, step70968⟩, True.intro⟩, step70969⟩, step70970⟩, True.intro⟩, step70971⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37666 : Forces 14 118 11 [1,7,0,4,0,6,0,0,0,10,9,3,2] [] Required := by
  refine priced 10003 [(1071,p 0x1b55320e61e39482c418820c2),(358,p 0x174d120e61e39482c418820c2)] ?_
  decide +kernel

theorem step20296 : Forces 14 118 10 [1,7,0,4,0,6,0,0,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step37660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37661⟩, True.intro⟩, step37662⟩, True.intro⟩, step37663⟩, step37664⟩, step37665⟩, step37666⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4602 : Forces 14 118 8 [1,0,7,4,0,6,0,0,0,0,0,3,2] [] Required := by
  refine priced 10001 [(581,p 0x1b6db5d524e622394818a3162882),(466,p 0xdb6aaa990730f18a4122082),(348,p 0xdaaaa688e730d14a4122082),(117,p 0x36aa69a239cc18a50e1882)] ?_
  decide +kernel

theorem step4603 : Forces 14 118 8 [1,0,0,4,7,6,0,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(81,p 0x1b6db5d524e610728839069a3082),(732,p 0x1b6db5d524e61072873906962882),(81,p 0x1b6d955320e61072873906962882),(244,p 0x6d54d344739838e1882),(163,p 0x36529444739c38a1082)] ?_
  decide +kernel

theorem step4604 : Forces 14 118 8 [1,0,0,4,0,6,7,0,0,0,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x1b6d754941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step10769 : Forces 14 118 9 [1,0,0,4,0,6,0,7,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc4472906962882),(2,p 0x1b6d529282641cc3c62904922082),(2,p 0x6d54c94a088e730629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37667 : Forces 14 118 11 [1,8,0,4,0,6,0,7,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step37668 : Forces 14 118 11 [1,8,10,4,0,6,0,7,0,0,0,3,2] [] Required := by
  refine priced 10000 [(1000,p 0x1b6d529282641cc3c62902946),(333,p 0xdb6a94941120e61a3148),(667,p 0xdaaa92941120e61a3148)] ?_
  decide +kernel

theorem step37669 : Forces 14 118 11 [1,8,0,4,10,6,0,7,0,0,0,3,2] [] Required := by
  refine priced 10003 [(179,p 0x6db6cd4a0a92730939441c834618830c2),(357,p 0x6db6cb4a0a92730839441c834618830c2),(357,p 0x6db6ca4a0992730839441c834518828c2),(357,p 0x1b5494a439ce)] ?_
  decide +kernel

theorem step37670 : Forces 14 118 11 [1,8,0,4,0,6,10,7,0,0,0,3,2] [] Required := by
  refine priced 80 [(1,p 0x6db6cd4a0524e292626414834518828c2),(4,p 0x6db54a4a04a4e25262239482c418820c2),(6,p 0x6db54a4a04a4e25261e314824418820c2),(1,p 0x36daa525025271e314824418820c2)] ?_
  decide +kernel

theorem step70972 : Forces 14 118 12 [1,8,0,4,0,6,0,7,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step70973 : Forces 14 118 12 [1,8,11,4,0,6,0,7,10,0,0,3,2] [] Required := by
  refine priced 10003 [(93,p 0x36d9aa48b520a94731320a40e51862883142),(185,p 0xdb6529229482649cc3c62902946),(1111,p 0xdb6529229482641cc3462902946),(185,p 0xdae529229482641cc3462902946),(185,p 0x6d529492641cc3462902946)] ?_
  decide +kernel

theorem step70974 : Forces 14 118 12 [1,8,0,4,11,6,0,7,10,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step70975 : Forces 14 118 12 [1,8,0,4,0,6,11,7,10,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step70976 : Forces 14 118 12 [1,8,0,4,0,6,0,7,10,11,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x366ad435691ab41528e622414834618830c2),(833,p 0xd9ab51320e61e314824418820c2)] ?_
  decide +kernel

theorem step117694 : Forces 14 118 13 [1,8,0,4,0,6,0,7,10,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step117695 : Forces 14 118 13 [1,8,12,4,0,6,0,7,10,0,11,3,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step117696 : Forces 14 118 13 [1,8,0,4,12,6,0,7,10,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step152514 : Forces 14 118 14 [1,8,0,4,0,6,12,7,10,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step152515 : Forces 14 118 14 [1,8,13,4,0,6,12,7,10,0,11,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step152516 : Forces 14 118 14 [1,8,0,4,13,6,12,7,10,0,11,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step152517 : Forces 14 118 14 [1,8,0,4,0,6,12,7,10,13,11,3,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step117697 : Forces 14 118 13 [1,8,0,4,0,6,12,7,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step152514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152515⟩, True.intro⟩, step152516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152517⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117698 : Forces 14 118 13 [1,8,0,4,0,6,0,7,10,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step70977 : Forces 14 118 12 [1,8,0,4,0,6,0,7,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step117694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117695⟩, True.intro⟩, step117696⟩, True.intro⟩, step117697⟩, True.intro⟩, True.intro⟩, step117698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37671 : Forces 14 118 11 [1,8,0,4,0,6,0,7,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step70972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70973⟩, True.intro⟩, step70974⟩, True.intro⟩, step70975⟩, True.intro⟩, True.intro⟩, step70976⟩, step70977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37672 : Forces 14 118 11 [1,8,0,4,0,6,0,7,0,10,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step70978 : Forces 14 118 12 [1,8,0,4,0,6,0,7,0,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step70979 : Forces 14 118 12 [1,8,11,4,0,6,0,7,0,0,10,3,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step70980 : Forces 14 118 12 [1,8,0,4,11,6,0,7,0,0,10,3,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step117699 : Forces 14 118 13 [1,8,0,4,0,6,11,7,0,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step117700 : Forces 14 118 13 [1,8,12,4,0,6,11,7,0,0,10,3,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step117701 : Forces 14 118 13 [1,8,0,4,12,6,11,7,0,0,10,3,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step169548 : Forces 14 118 15 [1,8,0,4,0,6,11,7,12,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step169549 : Forces 14 118 15 [1,8,14,4,0,6,11,7,12,0,10,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step169550 : Forces 14 118 15 [1,8,0,4,14,6,11,7,12,0,10,3,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step169551 : Forces 14 118 15 [1,8,0,4,0,6,11,7,12,14,10,3,2] [] Required := by
  refine collision 5 8 9 11 24 ?_
  decide +kernel

theorem step152518 : Forces 14 118 14 [1,8,0,4,0,6,11,7,12,0,10,3,2] [] Required := by
  refine splitGap ?_ step169548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169549⟩, True.intro⟩, step169550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169551⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117702 : Forces 14 118 13 [1,8,0,4,0,6,11,7,12,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152518
  decide +kernel

theorem step117703 : Forces 14 118 13 [1,8,0,4,0,6,11,7,0,12,10,3,2] [] Required := by
  refine priced 10000 [(526,p 0x6ca4a04a4e25262241482c418820c2),(1053,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step70981 : Forces 14 118 12 [1,8,0,4,0,6,11,7,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step117699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117700⟩, True.intro⟩, step117701⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117702⟩, step117703⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117704 : Forces 14 118 13 [1,8,0,4,0,6,0,7,11,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step117705 : Forces 14 118 13 [1,8,12,4,0,6,0,7,11,0,10,3,2] [] Required := by
  refine priced 40 [(1,p 0x365a9229482641cc3c62902946),(3,p 0x36529229482641cc3c62902946),(1,p 0x1b294914a41120e61a3148),(3,p 0xb94a49120e61a3148)] ?_
  decide +kernel

theorem step117706 : Forces 14 118 13 [1,8,0,4,12,6,0,7,11,0,10,3,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step117707 : Forces 14 118 13 [1,8,0,4,0,6,12,7,11,0,10,3,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step117708 : Forces 14 118 13 [1,8,0,4,0,6,0,7,11,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step70982 : Forces 14 118 12 [1,8,0,4,0,6,0,7,11,0,10,3,2] [] Required := by
  refine splitGap ?_ step117704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117705⟩, True.intro⟩, step117706⟩, True.intro⟩, step117707⟩, True.intro⟩, True.intro⟩, step117708⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70983 : Forces 14 118 12 [1,8,0,4,0,6,0,7,0,11,10,3,2] [] Required := by
  refine priced 16 [(1,p 0xd9a941524e622414834518828c2),(1,p 0xa92941120e61a314824418820c2)] ?_
  decide +kernel

theorem step37673 : Forces 14 118 11 [1,8,0,4,0,6,0,7,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step70978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70979⟩, True.intro⟩, step70980⟩, True.intro⟩, step70981⟩, True.intro⟩, step70982⟩, step70983⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20297 : Forces 14 118 10 [1,8,0,4,0,6,0,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step37667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37668⟩, True.intro⟩, step37669⟩, True.intro⟩, step37670⟩, True.intro⟩, step37671⟩, step37672⟩, step37673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10770 : Forces 14 118 9 [1,8,0,4,0,6,0,7,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20297
  decide +kernel

theorem step10771 : Forces 14 118 9 [1,0,8,4,0,6,0,7,0,0,0,3,2] [] Required := by
  refine priced 10004 [(323,p 0xdb6d96941524e622394818a3162882),(483,p 0xdb6a94941320e61e314818a3122082),(162,p 0x6db54a4a0990730f18a4122082),(484,p 0x6d954a4a0990730d18a4122082),(161,p 0x1b55325282239cc18a50e1882)] ?_
  decide +kernel

theorem step10772 : Forces 14 118 9 [1,0,0,4,8,6,0,7,0,0,0,3,2] [] Required := by
  refine priced 9998 [(189,p 0xdb6d96941524e610728839069a3082),(566,p 0xdb6d96941524e61072873906962882),(188,p 0xdb6c94941324e61072873906962882),(189,p 0xdaa4a5244739838a1082)] ?_
  decide +kernel

theorem step10773 : Forces 14 118 9 [1,0,0,4,0,6,8,7,0,0,0,3,2] [] Required := by
  refine priced 10002 [(182,p 0xdb6d9a940b49c524c4c929079a3082),(242,p 0xdb6a94940949c4a4c4472905922082),(970,p 0x6db54a4a04a4e3c62904922082),(121,p 0xd5ac992940529438a1082)] ?_
  decide +kernel

theorem step20298 : Forces 14 118 10 [1,0,0,4,0,6,0,7,8,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc4472906962882),(2,p 0xdb6529229482641cc3c62904922082),(2,p 0x6ca52888e730629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step70984 : Forces 14 118 12 [1,9,0,4,0,6,0,7,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step70985 : Forces 14 118 12 [1,9,11,4,0,6,0,7,8,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step70986 : Forces 14 118 12 [1,9,0,4,11,6,0,7,8,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step70987 : Forces 14 118 12 [1,9,0,4,0,6,11,7,8,0,0,3,2] [] Required := by
  refine priced 9998 [(270,p 0x36d9aa48d520528e29462649483c618830c2),(1014,p 0xdb6529229481e314824418820c2),(67,p 0x6d529491e314824418820c2)] ?_
  decide +kernel

theorem step70988 : Forces 14 118 12 [1,9,0,4,0,6,0,7,8,11,0,3,2] [] Required := by
  refine priced 10001 [(526,p 0x366ad435691ab41528e622414834618830c2),(527,p 0x1b356a16b49324e61a31482c418820c2)] ?_
  decide +kernel

theorem step117709 : Forces 14 118 13 [1,9,0,4,0,6,0,7,8,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step117710 : Forces 14 118 13 [1,9,12,4,0,6,0,7,8,0,11,3,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step117711 : Forces 14 118 13 [1,9,0,4,12,6,0,7,8,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step117712 : Forces 14 118 13 [1,9,0,4,0,6,12,7,8,0,11,3,2] [] Required := by
  refine priced 5002 [(141,p 0xd9aa48d520528e29462649483c618830c2),(493,p 0x36529229481e314824418820c2),(35,p 0x1529491a314824418820c2)] ?_
  decide +kernel

theorem step117713 : Forces 14 118 13 [1,9,0,4,0,6,0,7,8,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step70989 : Forces 14 118 12 [1,9,0,4,0,6,0,7,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step117709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117710⟩, True.intro⟩, step117711⟩, True.intro⟩, step117712⟩, True.intro⟩, True.intro⟩, step117713⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37674 : Forces 14 118 11 [1,9,0,4,0,6,0,7,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step70984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70985⟩, True.intro⟩, step70986⟩, True.intro⟩, step70987⟩, True.intro⟩, True.intro⟩, step70988⟩, step70989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20299 : Forces 14 118 10 [1,9,0,4,0,6,0,7,8,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step37674
  decide +kernel

theorem step20300 : Forces 14 118 10 [1,0,9,4,0,6,0,7,8,0,0,3,2] [] Required := by
  refine priced 10001 [(476,p 0x6db354916a41524e622394818a3162882),(476,p 0x6db294914a41320e61a314814a3122082),(477,p 0x36c94a49320e61a314814a3122082)] ?_
  decide +kernel

theorem step20301 : Forces 14 118 10 [1,0,0,4,9,6,0,7,8,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step20302 : Forces 14 118 10 [1,0,0,4,0,6,9,7,8,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step20303 : Forces 14 118 10 [1,0,0,4,0,6,0,7,8,9,0,3,2] [] Required := by
  refine priced 10001 [(417,p 0x6cd5a86ad231682a49cc4482906962882),(416,p 0x366ad431692649cc3c72905922082),(417,p 0x1b316a2641cc3462905922082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step20304 : Forces 14 118 10 [1,0,0,4,0,6,0,7,8,0,9,3,2] [] Required := by
  refine priced 9997 [(370,p 0x366a9235482a49cc4c829069a3082),(741,p 0x365a9229482649cc3c62905922082),(370,p 0x739c38a1082)] ?_
  decide +kernel

theorem step10774 : Forces 14 118 9 [1,0,0,4,0,6,0,7,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step20298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20299⟩, step20300⟩, True.intro⟩, step20301⟩, True.intro⟩, step20302⟩, True.intro⟩, True.intro⟩, step20303⟩, step20304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10775 : Forces 14 118 9 [1,0,0,4,0,6,0,7,0,8,0,3,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b2d282a49cc4472906962882),(1,p 0xd9ab51529282641cc3c62904922082)] ?_
  decide +kernel

theorem step20305 : Forces 14 118 10 [1,0,0,4,0,6,0,7,0,0,8,3,2] [9] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc4472906962882),(2,p 0x6d529282641cc3c62904922082),(2,p 0x154c94a088e730629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step117714 : Forces 14 118 13 [1,9,0,4,0,6,0,7,0,0,8,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step117715 : Forces 14 118 13 [1,9,12,4,0,6,0,7,0,0,8,3,2] [] Required := by
  refine priced 10 [(1,p 0x6d729282641cc3462902946),(1,p 0x2e99294111ce61a2948),(1,p 0x2a992940839c314a)] ?_
  decide +kernel

theorem step117716 : Forces 14 118 13 [1,9,0,4,12,6,0,7,0,0,8,3,2] [] Required := by
  refine priced 10000 [(625,p 0x1b6cd4a0a92730939441c834618830c2),(312,p 0x6d325282241cc24318818c2),(313,p 0x5d325282241cc24318818c2)] ?_
  decide +kernel

theorem step117717 : Forces 14 118 13 [1,9,0,4,0,6,12,7,0,0,8,3,2] [] Required := by
  refine priced 20 [(1,p 0x1b6cb4a04a4e252622414834418820c2),(2,p 0xdaa4a5025271e314824418820c2),(2,p 0x4a52)] ?_
  decide +kernel

theorem step169552 : Forces 14 118 15 [1,9,0,4,0,6,0,7,12,0,8,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step169553 : Forces 14 118 15 [1,9,14,4,0,6,0,7,12,0,8,3,2] [] Required := by
  refine priced 5 [(1,p 0x1b29492641cc3462902946)] ?_
  decide +kernel

theorem step169554 : Forces 14 118 15 [1,9,0,4,14,6,0,7,12,0,8,3,2] [] Required := by
  refine priced 12 [(1,p 0xd9aa48d520992730839441c834618830c2)] ?_
  decide +kernel

theorem step178564 : Forces 14 118 16 [1,9,0,4,0,6,14,7,12,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step178565 : Forces 14 118 16 [1,9,15,4,0,6,14,7,12,0,8,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step178566 : Forces 14 118 16 [1,9,0,4,15,6,14,7,12,0,8,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step178567 : Forces 14 118 16 [1,9,0,4,0,6,14,7,12,15,8,3,2] [] Required := by
  refine collision 5 8 8 10 27 ?_
  decide +kernel

theorem step169555 : Forces 14 118 15 [1,9,0,4,0,6,14,7,12,0,8,3,2] [] Required := by
  refine splitGap ?_ step178564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178565⟩, True.intro⟩, step178566⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178567⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169556 : Forces 14 118 15 [1,9,0,4,0,6,0,7,12,14,8,3,2] [] Required := by
  refine priced 10001 [(417,p 0x1524e622414834518828c2),(416,p 0x1324e61e39482c418820c2),(417,p 0x1320e61a31482c418820c2)] ?_
  decide +kernel

theorem step152519 : Forces 14 118 14 [1,9,0,4,0,6,0,7,12,0,8,3,2] [] Required := by
  refine splitGap ?_ step169552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169553⟩, True.intro⟩, step169554⟩, True.intro⟩, step169555⟩, True.intro⟩, True.intro⟩, step169556⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117718 : Forces 14 118 13 [1,9,0,4,0,6,0,7,12,0,8,3,2] [] Required := by
  refine advance 10 13 ?_ step152519
  decide +kernel

theorem step117719 : Forces 14 118 13 [1,9,0,4,0,6,0,7,0,12,8,3,2] [] Required := by
  refine priced 10001 [(417,p 0xd98941524e622414834518828c2),(416,p 0xc94941324e61e39482c418820c2),(417,p 0xa92941320e61a31482c418820c2)] ?_
  decide +kernel

theorem step70990 : Forces 14 118 12 [1,9,0,4,0,6,0,7,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step117714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117715⟩, True.intro⟩, step117716⟩, True.intro⟩, step117717⟩, True.intro⟩, step117718⟩, step117719⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37675 : Forces 14 118 11 [1,9,0,4,0,6,0,7,0,0,8,3,2] [] Required := by
  refine advance 10 12 ?_ step70990
  decide +kernel

theorem step20306 : Forces 14 118 10 [1,9,0,4,0,6,0,7,0,0,8,3,2] [] Required := by
  refine advance 0 2 ?_ step37675
  decide +kernel

theorem step20307 : Forces 14 118 10 [1,0,9,4,0,6,0,7,0,0,8,3,2] [] Required := by
  refine collision 2 4 10 13 13 ?_
  decide +kernel

theorem step20308 : Forces 14 118 10 [1,0,0,4,9,6,0,7,0,0,8,3,2] [] Required := by
  refine collision 3 5 10 13 13 ?_
  decide +kernel

theorem step20309 : Forces 14 118 10 [1,0,0,4,0,6,9,7,0,0,8,3,2] [] Required := by
  refine priced 10003 [(536,p 0x36c94940949c4a4c4472905922082),(893,p 0x1b54a4a04a4e3c62904922082),(357,p 0xaa64a5034529048a1082),(178,p 0x992940529438a1082),(179,p 0x25290a1082)] ?_
  decide +kernel

theorem step20310 : Forces 14 118 10 [1,0,0,4,0,6,0,7,9,0,8,3,2] [] Required := by
  refine priced 9997 [(370,p 0x366a9235482a49cc4c829069a3082),(741,p 0x365a9229482649cc3c62905922082),(370,p 0x739c38a1082)] ?_
  decide +kernel

theorem step20311 : Forces 14 118 10 [1,0,0,4,0,6,0,7,0,9,8,3,2] [] Required := by
  refine priced 10001 [(417,p 0x1b31282a49cc4482906962882),(416,p 0x1929282649cc3c72905922082),(417,p 0x1525282641cc3462905922082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step10776 : Forces 14 118 9 [1,0,0,4,0,6,0,7,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step20305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20306⟩, step20307⟩, True.intro⟩, step20308⟩, True.intro⟩, step20309⟩, True.intro⟩, step20310⟩, step20311⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4605 : Forces 14 118 8 [1,0,0,4,0,6,0,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10770⟩, step10771⟩, True.intro⟩, step10772⟩, True.intro⟩, step10773⟩, True.intro⟩, step10774⟩, step10775⟩, step10776⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
