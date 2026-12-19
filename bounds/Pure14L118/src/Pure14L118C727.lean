import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10380 : Forces 14 118 9 [1,4,0,0,0,6,0,7,0,0,3,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166db2d282a49cc44f34518828c2),(2,p 0x366b166d529282641cc3cd24418820c2),(2,p 0x366b1655325282239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step10381 : Forces 14 118 9 [1,4,8,0,0,6,0,7,0,0,3,0,2] [] Required := by
  refine priced 10000 [(84,p 0x1b358b36d9a941524e62278c41852082902),(336,p 0x1b358b36d96941524e62278c41852082902),(84,p 0x1b358b36d96941524e62268c41852082902),(252,p 0x1b358b36c96941324e62268c41852082902),(1009,p 0x6cd62cba64a504473986922106)] ?_
  decide +kernel

theorem step19561 : Forces 14 118 10 [1,4,0,8,0,6,0,7,0,0,3,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b36d96941524e622394834518828c2),(2,p 0x1b358b36a94941320e61e314824418820c2),(2,p 0x6cd62caa64a50447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step19562 : Forces 14 118 10 [1,4,9,8,0,6,0,7,0,0,3,0,2] [] Required := by
  refine priced 10002 [(517,p 0xd9ac59b6cb4a0a9273111ca40c51852882942),(62,p 0xd9ac59b5ca4a099073111ca40a51852882942),(27,p 0xd9ac59b5ca4a0990730f18a40a51852882942),(418,p 0x1b358b36b94941320e61e3148),(27,p 0x1b358b36b9294131ce61e3148),(10,p 0x1b358b3299294111ce61a3148),(99,p 0x1b358b2e99294111ce61a2948),(275,p 0x6cd62caa64a50447398314a),(89,p 0x1b358b2a992940839c314a),(10,p 0x6cd62ca92948839c294a),(179,p 0x1b358b12948739c294a)] ?_
  decide +kernel

theorem step19563 : Forces 14 118 10 [1,4,0,8,9,6,0,7,0,0,3,0,2] [] Required := by
  refine priced 10004 [(192,p 0xd9ac59b6cb4a0a92730839441c834618830c2),(577,p 0xd9ac59b6cb4a0a92730839439c834518828c2),(193,p 0xd9ac59b5cb4a0992730839439c834518828c2)] ?_
  decide +kernel

theorem step19564 : Forces 14 118 10 [1,4,0,8,0,6,9,7,0,0,3,0,2] [] Required := by
  refine priced 13 [(1,p 0xd9ac59b5ca4a04a4e25262239482c418820c2),(1,p 0xd9ac59b5c94a04a4e25261e314824418820c2)] ?_
  decide +kernel

theorem step36953 : Forces 14 118 11 [1,4,0,8,0,6,0,7,9,0,3,0,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ac59b354916a41524e622394834518828c2),(2,p 0xd9ac59b294914a41320e61e314824418820c2),(2,p 0x6cd62c5294447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step36954 : Forces 14 118 11 [1,4,10,8,0,6,0,7,9,0,3,0,2] [] Required := by
  refine priced 10002 [(517,p 0x6cd62cd9aa48b520a9273111ca40c51852882942),(62,p 0x6cd62cd96a48a52099073111ca40a51852882942),(27,p 0x6cd62cd96a48a520990730f18a40a51852882942),(418,p 0xd9ac59b2d4914a41320e61e3148),(27,p 0x6cd62cd96a4931ce61e3148),(10,p 0x1b358b18a5111ce61a3148),(99,p 0x1b358b16a5111ce61a2948),(275,p 0x6cd62c5294447398314a),(89,p 0x1b358b14a50839c314a),(10,p 0x1b358b14a50839c294a),(179,p 0xd9ac58739c294a)] ?_
  decide +kernel

theorem step36955 : Forces 14 118 11 [1,4,0,8,10,6,0,7,9,0,3,0,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step36956 : Forces 14 118 11 [1,4,0,8,0,6,10,7,9,0,3,0,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step36957 : Forces 14 118 11 [1,4,0,8,0,6,0,7,9,10,3,0,2] [] Required := by
  refine priced 58 [(4,p 0x366b16358a1ac49524e622394834518828c2),(2,p 0x1b358b1ac51320e61e314824418820c2),(2,p 0x366b16447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step69978 : Forces 14 118 12 [1,4,0,8,0,6,0,7,9,0,3,10,2] [11] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step69979 : Forces 14 118 12 [1,4,11,8,0,6,0,7,9,0,3,10,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step69980 : Forces 14 118 12 [1,4,0,8,11,6,0,7,9,0,3,10,2] [] Required := by
  refine priced 20 [(2,p 0xd9aa48b520992730839439c834518828c2),(1,p 0x39ce)] ?_
  decide +kernel

theorem step69981 : Forces 14 118 12 [1,4,0,8,0,6,11,7,9,0,3,10,2] [] Required := by
  refine priced 9996 [(270,p 0xd9aa48d5205a8e29462649483c618830c2),(946,p 0x325a9229481e314824418820c2),(135,p 0x1529491e314824418820c2)] ?_
  decide +kernel

theorem step69982 : Forces 14 118 12 [1,4,0,8,0,6,0,7,9,11,3,10,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step36958 : Forces 14 118 11 [1,4,0,8,0,6,0,7,9,0,3,10,2] [] Required := by
  refine splitGap ?_ step69978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69979⟩, True.intro⟩, step69980⟩, True.intro⟩, step69981⟩, True.intro⟩, True.intro⟩, step69982⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19565 : Forces 14 118 10 [1,4,0,8,0,6,0,7,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step36953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36954⟩, True.intro⟩, step36955⟩, True.intro⟩, step36956⟩, True.intro⟩, True.intro⟩, step36957⟩, True.intro⟩, step36958⟩, True.intro⟩
  decide +kernel

theorem step19566 : Forces 14 118 10 [1,4,0,8,0,6,0,7,0,9,3,0,2] [] Required := by
  refine priced 16 [(1,p 0xd9ac58d628d96941524e622394834518828c2),(1,p 0xd9ac58d628a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step36959 : Forces 14 118 11 [1,4,0,8,0,6,0,7,0,0,3,9,2] [10] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step36960 : Forces 14 118 11 [1,4,10,8,0,6,0,7,0,0,3,9,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step36961 : Forces 14 118 11 [1,4,0,8,10,6,0,7,0,0,3,9,2] [] Required := by
  refine priced 10000 [(132,p 0x1b6cd4a0b94730939449c834618830c2),(263,p 0x1b6cb4a0a92730839441c834618830c2),(197,p 0x1b6cb4a0992730839441c834618830c2),(263,p 0x1b6cb4a0992730839439c834518828c2),(263,p 0x2e4a5244739818c6)] ?_
  decide +kernel

theorem step36962 : Forces 14 118 11 [1,4,0,8,0,6,10,7,0,0,3,9,2] [] Required := by
  refine priced 10002 [(556,p 0x1b5c94a04a4e252622394824418820c2),(555,p 0x1b5c94a04a4e25261e314824418820c2),(556,p 0xdae4a5025271e314824418820c2),(555,p 0x94a4294a)] ?_
  decide +kernel

theorem step151827 : Forces 14 118 14 [1,4,0,8,0,6,0,7,10,0,3,9,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step151828 : Forces 14 118 14 [1,4,13,8,0,6,0,7,10,0,3,9,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step151829 : Forces 14 118 14 [1,4,0,8,13,6,0,7,10,0,3,9,2] [] Required := by
  refine priced 9997 [(833,p 0xd9aa48d520992730939441c834618830c2),(834,p 0x39ce)] ?_
  decide +kernel

theorem step178082 : Forces 14 118 16 [1,4,0,8,0,6,13,7,10,0,3,9,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step178083 : Forces 14 118 16 [1,4,15,8,0,6,13,7,10,0,3,9,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step183587 : Forces 14 118 17 [1,4,0,8,15,6,13,7,10,0,3,9,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183588 : Forces 14 118 17 [1,4,16,8,15,6,13,7,10,0,3,9,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step183589 : Forces 14 118 17 [1,4,0,8,15,6,13,7,10,16,3,9,2] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step178084 : Forces 14 118 16 [1,4,0,8,15,6,13,7,10,0,3,9,2] [] Required := by
  refine splitGap ?_ step183587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183589⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178085 : Forces 14 118 16 [1,4,0,8,0,6,13,7,10,15,3,9,2] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step169066 : Forces 14 118 15 [1,4,0,8,0,6,13,7,10,0,3,9,2] [] Required := by
  refine splitGap ?_ step178082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178083⟩, True.intro⟩, step178084⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178085⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151830 : Forces 14 118 14 [1,4,0,8,0,6,13,7,10,0,3,9,2] [] Required := by
  refine advance 10 13 ?_ step169066
  decide +kernel

theorem step151831 : Forces 14 118 14 [1,4,0,8,0,6,0,7,10,13,3,9,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step116397 : Forces 14 118 13 [1,4,0,8,0,6,0,7,10,0,3,9,2] [] Required := by
  refine splitGap ?_ step151827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151828⟩, True.intro⟩, step151829⟩, True.intro⟩, step151830⟩, True.intro⟩, True.intro⟩, step151831⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69983 : Forces 14 118 12 [1,4,0,8,0,6,0,7,10,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step116397
  decide +kernel

theorem step36963 : Forces 14 118 11 [1,4,0,8,0,6,0,7,10,0,3,9,2] [] Required := by
  refine advance 11 13 ?_ step69983
  decide +kernel

theorem step36964 : Forces 14 118 11 [1,4,0,8,0,6,0,7,0,10,3,9,2] [] Required := by
  refine priced 9999 [(172,p 0xd94941120e61e31482c418820c2),(1035,p 0xb94941120e61e314824318818c2),(172,p 0xb94941120e61a314824318818c2),(345,p 0xa9294111ce61a314824318818c2),(517,p 0x264a50447398314a1c318818c2),(345,p 0x264a503c7398314a1c318818c2)] ?_
  decide +kernel

theorem step19567 : Forces 14 118 10 [1,4,0,8,0,6,0,7,0,0,3,9,2] [] Required := by
  refine splitGap ?_ step36959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36960⟩, True.intro⟩, step36961⟩, True.intro⟩, step36962⟩, True.intro⟩, step36963⟩, step36964⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10382 : Forces 14 118 9 [1,4,0,8,0,6,0,7,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step19561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19562⟩, True.intro⟩, step19563⟩, True.intro⟩, step19564⟩, True.intro⟩, step19565⟩, step19566⟩, True.intro⟩, step19567⟩, True.intro⟩
  decide +kernel

theorem step10383 : Forces 14 118 9 [1,4,0,0,8,6,0,7,0,0,3,0,2] [] Required := by
  refine priced 10002 [(481,p 0x1b358b36d9a941724e612729134618830c2),(32,p 0x1b358b36d96941324e610728f34618830c2),(192,p 0x1b358b36b92941120e60e728d24418820c2),(801,p 0xd9ac5974c94a088e730b1c318818c2),(97,p 0xd9ac59725290e73891c318818c2)] ?_
  decide +kernel

theorem step10384 : Forces 14 118 9 [1,4,0,0,0,6,8,7,0,0,3,0,2] [] Required := by
  refine priced 100 [(1,p 0x1b358b36d9a940b49c5a4c4d344718838c2),(4,p 0x1b358b36b96940949c4a4c44f24418820c2),(1,p 0x1b358b36b96940949c4a4c44d24418820c2),(2,p 0x1b358b36a94940949c4a4c44d24418820c2),(2,p 0x1b358b36a92940949c4a4c44d24418820c2),(2,p 0xd9ac59b5494a04a4e3cd24418820c2),(6,p 0x6cd62cba64a503491c318818c2)] ?_
  decide +kernel

theorem step19568 : Forces 14 118 10 [1,4,0,0,0,6,0,7,8,0,3,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a922d482a49cc44f34518828c2),(2,p 0x1b358b36529229482641cc3cd24418820c2),(2,p 0x366b16294a2239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step19569 : Forces 14 118 10 [1,4,9,0,0,6,0,7,8,0,3,0,2] [] Required := by
  refine priced 50 [(1,p 0xd9ac59b35491aa41724e62678c41862083102),(2,p 0xd9ac59b314916a41324e62268c41852082902),(1,p 0xd9ac59b2d4916a41324e61e68a41842082102),(5,p 0x6cd62c5a944473986922106)] ?_
  decide +kernel

theorem step36965 : Forces 14 118 11 [1,4,0,9,0,6,0,7,8,0,3,0,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ac59b354916a41524e622394834518828c2),(2,p 0xd9ac59b294914a41320e61e314824418820c2),(2,p 0x6cd62c5294447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step36966 : Forces 14 118 11 [1,4,10,9,0,6,0,7,8,0,3,0,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step36967 : Forces 14 118 11 [1,4,0,9,10,6,0,7,8,0,3,0,2] [] Required := by
  refine priced 25 [(1,p 0x6cd62cd9aa48d520b94730939449c83c618830c2),(1,p 0x6cd62cd9aa48b520992730839439c834618830c2)] ?_
  decide +kernel

theorem step36968 : Forces 14 118 11 [1,4,0,9,0,6,10,7,8,0,3,0,2] [] Required := by
  refine priced 13 [(1,p 0x1b358b365a922d482239482c418820c2),(1,p 0xd9ac5992d491e314824418820c2)] ?_
  decide +kernel

theorem step36969 : Forces 14 118 11 [1,4,0,9,0,6,0,7,8,10,3,0,2] [] Required := by
  refine priced 58 [(4,p 0x366b16358a1ac49524e622394834518828c2),(2,p 0x1b358b1ac51320e61e314824418820c2),(2,p 0x366b16447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step36970 : Forces 14 118 11 [1,4,0,9,0,6,0,7,8,0,3,10,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step19570 : Forces 14 118 10 [1,4,0,9,0,6,0,7,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step36965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36966⟩, True.intro⟩, step36967⟩, True.intro⟩, step36968⟩, True.intro⟩, True.intro⟩, step36969⟩, True.intro⟩, step36970⟩, True.intro⟩
  decide +kernel

theorem step19571 : Forces 14 118 10 [1,4,0,0,9,6,0,7,8,0,3,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step19572 : Forces 14 118 10 [1,4,0,0,0,6,9,7,8,0,3,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step19573 : Forces 14 118 10 [1,4,0,0,0,6,0,7,8,9,3,0,2] [] Required := by
  refine priced 58 [(4,p 0x6cd62c6b1435892a49cc44f34518828c2),(2,p 0x366b16358a2641cc3cd24418820c2),(2,p 0x1b358b2239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step36971 : Forces 14 118 11 [1,4,0,0,0,6,0,7,8,0,3,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step36972 : Forces 14 118 11 [1,4,10,0,0,6,0,7,8,0,3,9,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step151832 : Forces 14 118 14 [1,4,0,10,0,6,0,7,8,0,3,9,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step151833 : Forces 14 118 14 [1,4,13,10,0,6,0,7,8,0,3,9,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c294a)] ?_
  decide +kernel

theorem step151834 : Forces 14 118 14 [1,4,0,10,13,6,0,7,8,0,3,9,2] [] Required := by
  refine priced 9997 [(833,p 0xd9aa48d520992730939441c834618830c2),(834,p 0x39ce)] ?_
  decide +kernel

theorem step151835 : Forces 14 118 14 [1,4,0,10,0,6,13,7,8,0,3,9,2] [] Required := by
  refine priced 9999 [(1333,p 0x365a9229481e314824418820c2),(667,p 0xa528314a1c318818c2),(2000,p 0x294a)] ?_
  decide +kernel

theorem step151836 : Forces 14 118 14 [1,4,0,10,0,6,0,7,8,13,3,9,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step116398 : Forces 14 118 13 [1,4,0,10,0,6,0,7,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step151832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151833⟩, True.intro⟩, step151834⟩, True.intro⟩, step151835⟩, True.intro⟩, True.intro⟩, step151836⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69984 : Forces 14 118 12 [1,4,0,10,0,6,0,7,8,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step116398
  decide +kernel

theorem step36973 : Forces 14 118 11 [1,4,0,10,0,6,0,7,8,0,3,9,2] [] Required := by
  refine advance 11 13 ?_ step69984
  decide +kernel

theorem step36974 : Forces 14 118 11 [1,4,0,0,10,6,0,7,8,0,3,9,2] [] Required := by
  refine priced 10000 [(116,p 0x1b35491aa41528e612728f34618830c2),(115,p 0x1b35491aa41524e612728f34618830c2),(116,p 0x1b35491aa41524e612728f34518828c2),(520,p 0x1b354916a41324e60e728d2c418820c2),(173,p 0xa52888e73091c318818c2),(1908,p 0x1ce71218c6)] ?_
  decide +kernel

theorem step36975 : Forces 14 118 11 [1,4,0,0,0,6,10,7,8,0,3,9,2] [] Required := by
  refine priced 10000 [(116,p 0x1b35491aa40a51c528c4cf34618830c2),(115,p 0xd9aa48d520528e4cf34618830c2),(116,p 0xd9aa48d520528e4cf34518828c2),(520,p 0x6cd5245a903cd2c418820c2),(173,p 0x52943491c318818c2),(1908,p 0x59218c6)] ?_
  decide +kernel

theorem step36976 : Forces 14 118 11 [1,4,0,0,0,6,0,7,8,10,3,9,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step19574 : Forces 14 118 10 [1,4,0,0,0,6,0,7,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step36971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36972⟩, step36973⟩, step36974⟩, True.intro⟩, step36975⟩, True.intro⟩, True.intro⟩, step36976⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10385 : Forces 14 118 9 [1,4,0,0,0,6,0,7,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step19568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19569⟩, step19570⟩, step19571⟩, True.intro⟩, step19572⟩, True.intro⟩, True.intro⟩, step19573⟩, True.intro⟩, step19574⟩, True.intro⟩
  decide +kernel

theorem step10386 : Forces 14 118 9 [1,4,0,0,0,6,0,7,0,8,3,0,2] [] Required := by
  refine priced 33 [(1,p 0x1b358b1ac51b2d282a49cc44f34518828c2),(1,p 0x1b358b1ac5192d282641cc44d24418820c2),(1,p 0x1b358b1ac51729282641cc3cd24418820c2),(1,p 0x1b358b1ac51529282241cc3cd24418820c2),(1,p 0x1b358b1ac51529282241cc3cd24318818c2)] ?_
  decide +kernel

theorem step19575 : Forces 14 118 10 [1,4,0,0,0,6,0,7,0,0,3,8,2] [9] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step19576 : Forces 14 118 10 [1,4,9,0,0,6,0,7,0,0,3,8,2] [] Required := by
  refine collision 1 3 10 13 13 ?_
  decide +kernel

theorem step116399 : Forces 14 118 13 [1,4,0,9,0,6,0,7,0,0,3,8,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step116400 : Forces 14 118 13 [1,4,12,9,0,6,0,7,0,0,3,8,2] [] Required := by
  refine priced 10 [(1,p 0x6d729282641cc3462902946),(1,p 0x2e99294111ce61a2948),(1,p 0x2a992940839c314a)] ?_
  decide +kernel

theorem step169067 : Forces 14 118 15 [1,4,0,9,12,6,0,7,0,0,3,8,2] [14] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step169068 : Forces 14 118 15 [1,4,14,9,12,6,0,7,0,0,3,8,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step169069 : Forces 14 118 15 [1,4,0,9,12,6,14,7,0,0,3,8,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step169070 : Forces 14 118 15 [1,4,0,9,12,6,0,7,14,0,3,8,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step169071 : Forces 14 118 15 [1,4,0,9,12,6,0,7,0,14,3,8,2] [] Required := by
  refine collision 3 6 9 13 27 ?_
  decide +kernel

theorem step151837 : Forces 14 118 14 [1,4,0,9,12,6,0,7,0,0,3,8,2] [] Required := by
  refine splitGap ?_ step169067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169068⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169069⟩, True.intro⟩, step169070⟩, step169071⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116401 : Forces 14 118 13 [1,4,0,9,12,6,0,7,0,0,3,8,2] [] Required := by
  refine advance 10 13 ?_ step151837
  decide +kernel

theorem step116402 : Forces 14 118 13 [1,4,0,9,0,6,12,7,0,0,3,8,2] [] Required := by
  refine priced 10002 [(833,p 0xdae525025271e314824418820c2),(834,p 0xdaa4a5025271e314824418820c2),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step169072 : Forces 14 118 15 [1,4,0,9,0,6,0,7,12,0,3,8,2] [14] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step169073 : Forces 14 118 15 [1,4,14,9,0,6,0,7,12,0,3,8,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step178086 : Forces 14 118 16 [1,4,0,9,14,6,0,7,12,0,3,8,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step178087 : Forces 14 118 16 [1,4,15,9,14,6,0,7,12,0,3,8,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step183590 : Forces 14 118 17 [1,4,0,9,14,6,15,7,12,0,3,8,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183591 : Forces 14 118 17 [1,4,16,9,14,6,15,7,12,0,3,8,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step183592 : Forces 14 118 17 [1,4,0,9,14,6,15,7,12,16,3,8,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step178088 : Forces 14 118 16 [1,4,0,9,14,6,15,7,12,0,3,8,2] [] Required := by
  refine splitGap ?_ step183590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183591⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183592⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178089 : Forces 14 118 16 [1,4,0,9,14,6,0,7,12,15,3,8,2] [] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step169074 : Forces 14 118 15 [1,4,0,9,14,6,0,7,12,0,3,8,2] [] Required := by
  refine splitGap ?_ step178086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178087⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178088⟩, True.intro⟩, True.intro⟩, step178089⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169075 : Forces 14 118 15 [1,4,0,9,0,6,14,7,12,0,3,8,2] [] Required := by
  refine priced 6 [(1,p 0x1b2d491e314824418820c2)] ?_
  decide +kernel

theorem step169076 : Forces 14 118 15 [1,4,0,9,0,6,0,7,12,14,3,8,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step151838 : Forces 14 118 14 [1,4,0,9,0,6,0,7,12,0,3,8,2] [] Required := by
  refine splitGap ?_ step169072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169073⟩, True.intro⟩, step169074⟩, True.intro⟩, step169075⟩, True.intro⟩, True.intro⟩, step169076⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116403 : Forces 14 118 13 [1,4,0,9,0,6,0,7,12,0,3,8,2] [] Required := by
  refine advance 10 13 ?_ step151838
  decide +kernel

theorem step116404 : Forces 14 118 13 [1,4,0,9,0,6,0,7,0,12,3,8,2] [] Required := by
  refine priced 10003 [(556,p 0xc96941320e61e314824418820c2),(1111,p 0xa94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step69985 : Forces 14 118 12 [1,4,0,9,0,6,0,7,0,0,3,8,2] [] Required := by
  refine splitGap ?_ step116399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116400⟩, True.intro⟩, step116401⟩, True.intro⟩, step116402⟩, True.intro⟩, step116403⟩, step116404⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36977 : Forces 14 118 11 [1,4,0,9,0,6,0,7,0,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step69985
  decide +kernel

theorem step19577 : Forces 14 118 10 [1,4,0,9,0,6,0,7,0,0,3,8,2] [] Required := by
  refine advance 11 13 ?_ step36977
  decide +kernel

theorem step19578 : Forces 14 118 10 [1,4,0,0,9,6,0,7,0,0,3,8,2] [] Required := by
  refine priced 10006 [(556,p 0x36d9a941524e612729134618830c2),(555,p 0x194c94a088e730b1c318818c2),(556,p 0x174c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step19579 : Forces 14 118 10 [1,4,0,0,0,6,9,7,0,0,3,8,2] [] Required := by
  refine priced 9 [(1,p 0x1b54a4a04a4e3cd24418820c2),(1,p 0xba64a503491c318818c2),(1,p 0x1525291a2108),(1,p 0x94a42108)] ?_
  decide +kernel

theorem step19580 : Forces 14 118 10 [1,4,0,0,0,6,0,7,9,0,3,8,2] [] Required := by
  refine priced 9999 [(833,p 0x366a922d482649cc3cd2c418820c2),(834,p 0x2d4a2239cc3491c318818c2),(1666,p 0x739c59218c6),(1667,p 0x162108)] ?_
  decide +kernel

theorem step19581 : Forces 14 118 10 [1,4,0,0,0,6,0,7,0,9,3,8,2] [] Required := by
  refine priced 10002 [(833,p 0x1b29282641cc3cd24418820c2),(834,p 0x1529282241cc3cd24418820c2)] ?_
  decide +kernel

theorem step10387 : Forces 14 118 9 [1,4,0,0,0,6,0,7,0,0,3,8,2] [] Required := by
  refine splitGap ?_ step19575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19576⟩, step19577⟩, step19578⟩, True.intro⟩, step19579⟩, True.intro⟩, step19580⟩, step19581⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4478 : Forces 14 118 8 [1,4,0,0,0,6,0,7,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step10380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10381⟩, step10382⟩, step10383⟩, True.intro⟩, step10384⟩, True.intro⟩, step10385⟩, step10386⟩, True.intro⟩, step10387⟩, True.intro⟩
  decide +kernel

end Pure14L118
