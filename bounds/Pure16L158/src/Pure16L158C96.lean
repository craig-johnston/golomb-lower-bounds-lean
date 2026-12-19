import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3516 : Forces 16 158 11 [1,3,0,0,0,0,6,0,0,0,9,0,8,5,2] [10] Required := by
  refine priced 118 [(4,p 0x7cf62cfb2b9683954cf34618830c2),(4,p 0x7cf62cdb2b94839344f34518828c2),(4,p 0x7cc62cbaea9283913cb24418820c2),(2,p 0x318c2a990840d2c91c318818c2)] ?_
  decide +kernel

theorem step3517 : Forces 16 158 11 [1,3,10,0,0,0,6,0,0,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 12 14 13 ?_
  decide +kernel

theorem step7839 : Forces 16 158 12 [1,3,0,10,0,0,6,0,0,0,9,0,8,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167d95cb41caa6394834618830c2),(4,p 0x3e7b166d95ca41c9a2394834518828c2),(4,p 0x3e63165d754941c89e294824418820c2),(2,p 0x631855321081a294a1c318818c2)] ?_
  decide +kernel

theorem step7840 : Forces 16 158 12 [1,3,11,10,0,0,6,0,0,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 12 15 15 ?_
  decide +kernel

theorem step7841 : Forces 16 158 12 [1,3,0,10,11,0,6,0,0,0,9,0,8,5,2] [] Required := by
  refine priced 10001 [(111,p 0x1f3d8b3ecae5a0e54931441883c718838c2),(140,p 0x1f3d8b36cae5a0e4c8314398834518828c2),(418,p 0x1f3d8b36cae520e4c8314398834518828c2),(139,p 0x1f3d8b32bae520e4c831439882c518828c2),(167,p 0x1f358b32bae520e44731439882c518828c2),(251,p 0x2a4a52)] ?_
  decide +kernel

theorem step7842 : Forces 16 158 12 [1,3,0,10,0,11,6,0,0,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(68,p 0x1f3d8b3edae5a0e29062641483c718838c2),(680,p 0x1f3d8b36bae520e25062239482c518828c2),(272,p 0x1f358b2eba64a0e21061e314824418820c2),(68,p 0x1f318b2eba64a0e21061e314824418820c2),(273,p 0x63185d344841c294a1c318818c2),(952,p 0x2a4a52)] ?_
  decide +kernel

theorem step7843 : Forces 16 158 12 [1,3,0,10,0,0,6,11,0,0,9,0,8,5,2] [] Required := by
  refine priced 10001 [(182,p 0x1f3d8b36c96940b49c9a2394834518828c2),(545,p 0x1f3d8b36b96940b49c9a239482c518828c2),(182,p 0x1f3d8b36b96940a49c9a239482c518828c2),(182,p 0x1b318b2ea92940949c89a294824418820c2),(182,p 0x18c61725291e294a1c318818c2)] ?_
  decide +kernel

theorem step7844 : Forces 16 158 12 [1,3,0,10,0,0,6,0,11,0,9,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x1f3d8b325a925ca41c99e39482c518828c2),(1,p 0xa528318c)] ?_
  decide +kernel

theorem step7845 : Forces 16 158 12 [1,3,0,10,0,0,6,0,0,11,9,0,8,5,2] [] Required := by
  refine priced 10000 [(667,p 0x1f3d8b1ac5175ca41c9a239482c518828c2),(333,p 0x1f3d8b1ac5175ca41c99e39482c518828c2),(333,p 0x1321081e294a1c318818c2),(667,p 0x94a4318c)] ?_
  decide +kernel

theorem step7846 : Forces 16 158 12 [1,3,0,10,0,0,6,0,0,0,9,11,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x7d95cb41caa6394834618830c2),(4,p 0x6d95ca41c9a2394834518828c2),(4,p 0x5d754941c89e294824418820c2),(2,p 0x55321081a294a1c318818c2)] ?_
  decide +kernel

theorem step3518 : Forces 16 158 11 [1,3,0,10,0,0,6,0,0,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step7839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7840⟩, True.intro⟩, step7841⟩, step7842⟩, True.intro⟩, step7843⟩, step7844⟩, step7845⟩, True.intro⟩, step7846⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7847 : Forces 16 158 12 [1,3,0,0,10,0,6,0,0,0,9,0,8,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167d95cb41ca92628f34618830c2),(4,p 0x3e7b166d95ca41c990628f34518828c2),(4,p 0x3e63165d754941c88e628b24418820c2),(2,p 0x631855321080c63091c318818c2)] ?_
  decide +kernel

theorem step7848 : Forces 16 158 12 [1,3,11,0,10,0,6,0,0,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 12 15 15 ?_
  decide +kernel

theorem step7849 : Forces 16 158 12 [1,3,0,11,10,0,6,0,0,0,9,0,8,5,2] [] Required := by
  refine priced 10001 [(111,p 0x1f3d8b3ecae5a0e54931441883c718838c2),(140,p 0x1f3d8b36cae5a0e4c8314398834518828c2),(418,p 0x1f3d8b36cae520e4c8314398834518828c2),(139,p 0x1f3d8b32bae520e4c831439882c518828c2),(167,p 0x1f358b32bae520e44731439882c518828c2),(251,p 0x2a4a52)] ?_
  decide +kernel

theorem step7850 : Forces 16 158 12 [1,3,0,0,10,11,6,0,0,0,9,0,8,5,2] [] Required := by
  refine priced 10001 [(377,p 0x1f3d8b3edae5a0e29061282913c618830c2),(378,p 0x1f3d8b36bae520e250610828f2c518828c2),(188,p 0x6cc62cbaa99083891c318818c2),(378,p 0x318c2a99084091c318818c2)] ?_
  decide +kernel

theorem step7851 : Forces 16 158 12 [1,3,0,0,10,0,6,11,0,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0x1f3d8b36b96940b49c990628f2c518828c2),(477,p 0x18c61525290c63091c318818c2)] ?_
  decide +kernel

theorem step13538 : Forces 16 158 13 [1,3,0,0,10,0,6,0,11,0,9,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41ca92628f34618830c2),(4,p 0x1f3d8b3662925ca41c990628f34518828c2),(4,p 0x1f318b2e5a9254941c88e628b24418820c2),(2,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step13539 : Forces 16 158 13 [1,3,12,0,10,0,6,0,11,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step13540 : Forces 16 158 13 [1,3,0,12,10,0,6,0,11,0,9,0,8,5,2] [] Required := by
  refine priced 10004 [(192,p 0xf9ec59f35492e5a0e54931441883c718838c2),(193,p 0xf9ec59b31492e5a0e4c8314398834518828c2),(577,p 0xf9ec5992d492e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step13541 : Forces 16 158 13 [1,3,0,0,10,12,6,0,11,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(167,p 0xf9ec59f35492e5a0e29061282913c718838c2),(500,p 0xf9ec59b31492e520e250610828f2c518828c2),(166,p 0xf9ec59b2d492e520e250610828f2c518828c2),(500,p 0x18c60b52889083891c318818c2)] ?_
  decide +kernel

theorem step13542 : Forces 16 158 13 [1,3,0,0,10,0,6,12,11,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(144,p 0xf9ec59b314916a40b51ca9262913c618830c2),(144,p 0xf9ec59b314916a40b51c992628f34518828c2),(431,p 0xf9ec59b314916a40b51c992628f2c518828c2),(144,p 0xf9ec59b314916a40a51c990628f2c518828c2),(504,p 0x6318294a0c63091c318818c2)] ?_
  decide +kernel

theorem step13543 : Forces 16 158 13 [1,3,0,0,10,0,6,0,11,12,9,0,8,5,2] [] Required := by
  refine priced 9999 [(417,p 0xf9ec58e62863125ca41c990628f2c518828c2),(416,p 0x7cf62c6b145ca41c990628f2c518828c2),(834,p 0x631844841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step13544 : Forces 16 158 13 [1,3,0,0,10,0,6,0,11,0,9,12,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41ca92628f34618830c2),(4,p 0x3662925ca41c990628f34518828c2),(4,p 0x2e5a9254941c88e628b24418820c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step7852 : Forces 16 158 12 [1,3,0,0,10,0,6,0,11,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step13538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13539⟩, step13540⟩, True.intro⟩, step13541⟩, True.intro⟩, step13542⟩, True.intro⟩, step13543⟩, True.intro⟩, step13544⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7853 : Forces 16 158 12 [1,3,0,0,10,0,6,0,0,11,9,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1f3d8b1ac5195ca41c990628f2c518828c2),(834,p 0x18c61544841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step7854 : Forces 16 158 12 [1,3,0,0,10,0,6,0,0,0,9,11,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x7d95cb41ca92628f34618830c2),(4,p 0x6d95ca41c990628f34518828c2),(4,p 0x5d754941c88e628b24418820c2),(2,p 0x55321080c63091c318818c2)] ?_
  decide +kernel

theorem step3519 : Forces 16 158 11 [1,3,0,0,10,0,6,0,0,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step7847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7848⟩, step7849⟩, True.intro⟩, step7850⟩, True.intro⟩, step7851⟩, step7852⟩, step7853⟩, True.intro⟩, step7854⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7855 : Forces 16 158 12 [1,3,0,0,0,10,6,0,0,0,9,0,8,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167d95cb41c520c4cf34618830c2),(4,p 0x3e7b166d95ca41c4a0c44f34518828c2),(4,p 0x3e63165d754941c420c3cb24418820c2),(2,p 0xc630aa642102c91c318818c2)] ?_
  decide +kernel

theorem step7856 : Forces 16 158 12 [1,3,11,0,0,10,6,0,0,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 12 15 15 ?_
  decide +kernel

theorem step7857 : Forces 16 158 12 [1,3,0,11,0,10,6,0,0,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(68,p 0x1f3d8b3edae5a0e29062641483c718838c2),(680,p 0x1f3d8b36bae520e25062239482c518828c2),(272,p 0x1f358b2eba64a0e21061e314824418820c2),(68,p 0x1f318b2eba64a0e21061e314824418820c2),(273,p 0x63185d344841c294a1c318818c2),(952,p 0x2a4a52)] ?_
  decide +kernel

theorem step7858 : Forces 16 158 12 [1,3,0,0,11,10,6,0,0,0,9,0,8,5,2] [] Required := by
  refine priced 10001 [(377,p 0x1f3d8b3edae5a0e29061282913c618830c2),(378,p 0x1f3d8b36bae520e250610828f2c518828c2),(188,p 0x6cc62cbaa99083891c318818c2),(378,p 0x318c2a99084091c318818c2)] ?_
  decide +kernel

theorem step7859 : Forces 16 158 12 [1,3,0,0,0,10,6,11,0,0,9,0,8,5,2] [] Required := by
  refine priced 10004 [(423,p 0x1f3d8b3ec96940b49c524c4d134618830c2),(70,p 0x1f3d8b32b96940949c4a4c44f2c418820c2),(141,p 0x1f3d8b32b94940949c4a4c44d24418820c2),(352,p 0x1f358b2eb94940949c4a4c3cd24418820c2),(493,p 0x318c2e4a522c91c318818c2)] ?_
  decide +kernel

theorem step13545 : Forces 16 158 13 [1,3,0,0,0,10,6,0,11,0,9,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x1f3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x1f318b2e5a9254941c420c3cb24418820c2),(2,p 0x18c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step13546 : Forces 16 158 13 [1,3,12,0,0,10,6,0,11,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step20440 : Forces 16 158 15 [1,3,0,12,0,10,6,0,11,0,9,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step20441 : Forces 16 158 15 [1,3,14,12,0,10,6,0,11,0,9,0,8,5,2] [] Required := by
  refine priced 10 [(1,p 0xf9cc5972d49264a0e21061e3148),(1,p 0x6cc62cb96a49321071a2948),(2,p 0x14a508420294a)] ?_
  decide +kernel

theorem step20442 : Forces 16 158 15 [1,3,0,12,14,10,6,0,11,0,9,0,8,5,2] [] Required := by
  refine priced 10006 [(253,p 0x7cf62cf9ea4972d0716830941442083c718838c2),(50,p 0x3e7b166cc524b96838a4184a0a34618830c2),(202,p 0x3e7b166cc524b948389418420a34618830c2),(354,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step20443 : Forces 16 158 15 [1,3,0,12,0,10,6,14,11,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3e7b1664b5245a9029472239482c518828c2),(278,p 0x3e7b1664b5245a9029471e314824418820c2),(278,p 0xb528294a1c318818c2),(555,p 0x5294)] ?_
  decide +kernel

theorem step25640 : Forces 16 158 18 [1,3,0,12,0,10,6,0,11,14,9,0,8,5,2] [17] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e290626394834618830c2),(4,p 0x7cf62c6b1431892e520e250622394834518828c2),(4,p 0x1f318b2a4a0e21061e294824418820c2),(2,p 0x18c608420294a1c318818c2)] ?_
  decide +kernel

theorem step25641 : Forces 16 158 18 [1,3,17,12,0,10,6,0,11,14,9,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1f358b264a0e21061e2948),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step25642 : Forces 16 158 18 [1,3,0,12,17,10,6,0,11,14,9,0,8,5,2] [] Required := by
  refine priced 15 [(1,p 0x3e7b163d8a1cc4972d0716830941442083c718838c2)] ?_
  decide +kernel

theorem step25643 : Forces 16 158 18 [1,3,0,12,0,10,6,17,11,14,9,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step25644 : Forces 16 158 18 [1,3,0,12,0,10,6,0,11,14,9,17,8,5,2] [] Required := by
  refine collision 8 10 11 13 25 ?_
  decide +kernel

theorem step24314 : Forces 16 158 17 [1,3,0,12,0,10,6,0,11,14,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step25640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25641⟩, True.intro⟩, step25642⟩, True.intro⟩, True.intro⟩, step25643⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25644⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22475 : Forces 16 158 16 [1,3,0,12,0,10,6,0,11,14,9,0,8,5,2] [] Required := by
  refine advance 5 7 ?_ step24314
  decide +kernel

theorem step20444 : Forces 16 158 15 [1,3,0,12,0,10,6,0,11,14,9,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step22475
  decide +kernel

theorem step20445 : Forces 16 158 15 [1,3,0,12,0,10,6,0,11,0,9,14,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290626394834618830c2),(4,p 0x1b31492e520e250622394834518828c2),(4,p 0x172d492a4a0e21061e294824418820c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step18138 : Forces 16 158 14 [1,3,0,12,0,10,6,0,11,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step20440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20441⟩, True.intro⟩, step20442⟩, True.intro⟩, True.intro⟩, step20443⟩, True.intro⟩, step20444⟩, True.intro⟩, step20445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13547 : Forces 16 158 13 [1,3,0,12,0,10,6,0,11,0,9,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18138
  decide +kernel

theorem step13548 : Forces 16 158 13 [1,3,0,0,12,10,6,0,11,0,9,0,8,5,2] [] Required := by
  refine priced 125 [(4,p 0xf9ec59f3d492e5a0e2d061482913c718838c2),(1,p 0xf9ec5992d492a520e250610828f2c518828c2),(5,p 0xf9ec5992d492a520e250610828f2c418820c2),(7,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step13549 : Forces 16 158 13 [1,3,0,0,0,10,6,12,11,0,9,0,8,5,2] [] Required := by
  refine priced 10000 [(49,p 0xf9ec59f354916a40b51c528c4cf2c518828c2),(50,p 0x7cf62cd98a48b5205a8e4cf2c518828c2),(518,p 0x7cf62cc96a48b5205a8e4cf2c518828c2),(50,p 0x7cf62cc96a48b5205a8e4cf24418820c2),(49,p 0x7cf62cc96a48b520528e44b24418820c2),(642,p 0x3e63165cb52452903cb24418820c2)] ?_
  decide +kernel

theorem step13550 : Forces 16 158 13 [1,3,0,0,0,10,6,0,11,12,9,0,8,5,2] [] Required := by
  refine priced 99 [(4,p 0xf9ec58f6287b1264b41c5a0c4d13c718838c2),(2,p 0xf9ec58e62863125cb41c520c44f2c518828c2),(2,p 0x318c26420e2c91c318818c2),(5,p 0xc63042102c91c318818c2),(4,p 0x2108)] ?_
  decide +kernel

theorem step13551 : Forces 16 158 13 [1,3,0,0,0,10,6,0,11,0,9,12,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41c520c4cf34618830c2),(4,p 0x3662925ca41c4a0c44f34518828c2),(4,p 0x2e5a9254941c420c3cb24418820c2),(2,p 0xa52842102c91c318818c2)] ?_
  decide +kernel

theorem step7860 : Forces 16 158 12 [1,3,0,0,0,10,6,0,11,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step13545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13546⟩, step13547⟩, step13548⟩, True.intro⟩, True.intro⟩, step13549⟩, True.intro⟩, step13550⟩, True.intro⟩, step13551⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7861 : Forces 16 158 12 [1,3,0,0,0,10,6,0,0,11,9,0,8,5,2] [] Required := by
  refine priced 9997 [(217,p 0x1f3d8b1ec51f64b41c5a0c4d13c718838c2),(218,p 0x1f3d8b1ec5195cb41c520c4cf34618830c2),(217,p 0x1f3d8b1ec5195cb41c520c44f34518828c2),(435,p 0xc6309a2420e2c91c318818c2),(217,p 0x318c2642102c91c318818c2)] ?_
  decide +kernel

theorem step7862 : Forces 16 158 12 [1,3,0,0,0,10,6,0,0,0,9,11,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x7d95cb41c520c4cf34618830c2),(4,p 0x6d95ca41c4a0c44f34518828c2),(4,p 0x5d754941c420c3cb24418820c2),(2,p 0xaa642102c91c318818c2)] ?_
  decide +kernel

theorem step3520 : Forces 16 158 11 [1,3,0,0,0,10,6,0,0,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step7855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7856⟩, step7857⟩, step7858⟩, True.intro⟩, True.intro⟩, step7859⟩, step7860⟩, step7861⟩, True.intro⟩, step7862⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3521 : Forces 16 158 11 [1,3,0,0,0,0,6,10,0,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0x3e7b166d72d2816939344f2c518828c2),(477,p 0xc630a92948d2c91c318818c2)] ?_
  decide +kernel

theorem step7863 : Forces 16 158 12 [1,3,0,0,0,0,6,0,10,0,9,0,8,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524b9683954cf34618830c2),(4,p 0x3e7b166cc524b94839344f34518828c2),(4,p 0x3e63165cb524a9283913cb24418820c2),(2,p 0x6318294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step7864 : Forces 16 158 12 [1,3,11,0,0,0,6,0,10,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 12 15 15 ?_
  decide +kernel

theorem step13552 : Forces 16 158 13 [1,3,0,11,0,0,6,0,10,0,9,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41caa6394834618830c2),(4,p 0x1f3d8b3662925ca41c9a2394834518828c2),(4,p 0x1f318b2e5a9254941c89e294824418820c2),(2,p 0xc630529421081a294a1c318818c2)] ?_
  decide +kernel

theorem step13553 : Forces 16 158 13 [1,3,12,11,0,0,6,0,10,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step13554 : Forces 16 158 13 [1,3,0,11,12,0,6,0,10,0,9,0,8,5,2] [] Required := by
  refine priced 10004 [(192,p 0xf9ec59f35492e5a0e54931441883c718838c2),(193,p 0xf9ec59b31492e5a0e4c8314398834518828c2),(577,p 0xf9ec5992d492e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step20446 : Forces 16 158 15 [1,3,0,11,0,12,6,0,10,0,9,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step20447 : Forces 16 158 15 [1,3,14,11,0,12,6,0,10,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step20448 : Forces 16 158 15 [1,3,0,11,14,12,6,0,10,0,9,0,8,5,2] [] Required := by
  refine priced 10004 [(455,p 0x3e7b166cc524b948389418420a34518828c2),(454,p 0x3e7b1664b524b948389418420a2c518828c2),(152,p 0x1f358b2e5a9254941c420c2c518828c2)] ?_
  decide +kernel

theorem step20449 : Forces 16 158 15 [1,3,0,11,0,12,6,14,10,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3e7b1664b5245a9029472239482c518828c2),(278,p 0x3e7b1664b5245a9029471e314824418820c2),(278,p 0xb528294a1c318818c2),(555,p 0x5294)] ?_
  decide +kernel

theorem step24315 : Forces 16 158 17 [1,3,0,11,0,12,6,0,10,14,9,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e290626394834618830c2),(4,p 0x7cf62c6b1431892e520e250622394834518828c2),(4,p 0x1f318b2a4a0e21061e294824418820c2),(2,p 0x18c608420294a1c318818c2)] ?_
  decide +kernel

theorem step24316 : Forces 16 158 17 [1,3,16,11,0,12,6,0,10,14,9,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1f358b264a0e21061e2948),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step24317 : Forces 16 158 17 [1,3,0,11,16,12,6,0,10,14,9,0,8,5,2] [] Required := by
  refine priced 9999 [(417,p 0x3e7b163d8a1ac4972d0714830941442083c718838c2),(416,p 0xf9ec58d628b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step24318 : Forces 16 158 17 [1,3,0,11,0,12,6,16,10,14,9,0,8,5,2] [] Required := by
  refine priced 10000 [(667,p 0x3e7b16318a2239482c518828c2),(666,p 0x1f358b1e314824418820c2)] ?_
  decide +kernel

theorem step24319 : Forces 16 158 17 [1,3,0,11,0,12,6,0,10,14,9,16,8,5,2] [] Required := by
  refine collision 8 10 11 13 24 ?_
  decide +kernel

theorem step22476 : Forces 16 158 16 [1,3,0,11,0,12,6,0,10,14,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step24315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24316⟩, True.intro⟩, step24317⟩, True.intro⟩, True.intro⟩, step24318⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24319⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20450 : Forces 16 158 15 [1,3,0,11,0,12,6,0,10,14,9,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step22476
  decide +kernel

theorem step20451 : Forces 16 158 15 [1,3,0,11,0,12,6,0,10,0,9,14,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290626394834618830c2),(4,p 0x1b31492e520e250622394834518828c2),(4,p 0x172d492a4a0e21061e294824418820c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step18139 : Forces 16 158 14 [1,3,0,11,0,12,6,0,10,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step20446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20447⟩, True.intro⟩, step20448⟩, True.intro⟩, True.intro⟩, step20449⟩, True.intro⟩, step20450⟩, True.intro⟩, step20451⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13555 : Forces 16 158 13 [1,3,0,11,0,12,6,0,10,0,9,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18139
  decide +kernel

theorem step13556 : Forces 16 158 13 [1,3,0,11,0,0,6,12,10,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0xf9ec5992d4916a40b51c9a239482c518828c2),(417,p 0x7cc62cb96a48a52089e294824418820c2)] ?_
  decide +kernel

theorem step20452 : Forces 16 158 15 [1,3,0,11,0,0,6,0,10,12,9,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125cb41caa6394834618830c2),(4,p 0xf9ec58d62863125ca41c9a2394834518828c2),(4,p 0x3e631654941c89e294824418820c2),(2,p 0x631821081a294a1c318818c2)] ?_
  decide +kernel

theorem step20453 : Forces 16 158 15 [1,3,14,11,0,0,6,0,10,12,9,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x631821081a294a)] ?_
  decide +kernel

theorem step20454 : Forces 16 158 15 [1,3,0,11,14,0,6,0,10,12,9,0,8,5,2] [] Required := by
  refine priced 9999 [(476,p 0x3e7b16358a2e520e4c831439882c518828c2),(476,p 0x3e7b16358a2e520e4c731439882c518828c2),(477,p 0x631844841c398c1c318818c2),(952,p 0x318c)] ?_
  decide +kernel

theorem step24320 : Forces 16 158 17 [1,3,0,11,0,14,6,0,10,12,9,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e290626394834618830c2),(4,p 0x7cf62c6b1431892e520e250622394834518828c2),(4,p 0x1f318b2a4a0e21061e294824418820c2),(2,p 0x18c608420294a1c318818c2)] ?_
  decide +kernel

theorem step24321 : Forces 16 158 17 [1,3,16,11,0,14,6,0,10,12,9,0,8,5,2] [] Required := by
  refine collision 0 4 8 11 31 ?_
  decide +kernel

theorem step25645 : Forces 16 158 18 [1,3,0,11,16,14,6,0,10,12,9,0,8,5,2] [17] Required := by
  refine priced 118 [(4,p 0x1f3d8b1ec50c624b96838a4184a0a34618830c2),(4,p 0x1f3d8b1ac50c624b948389418420a34518828c2),(4,p 0x3e631654941c420c24418820c2),(2,p 0xc63042101c318818c2)] ?_
  decide +kernel

theorem step25646 : Forces 16 158 18 [1,3,17,11,16,14,6,0,10,12,9,0,8,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step25647 : Forces 16 158 18 [1,3,0,11,16,14,6,17,10,12,9,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 27 ?_
  decide +kernel

theorem step25648 : Forces 16 158 18 [1,3,0,11,16,14,6,0,10,12,9,17,8,5,2] [] Required := by
  refine collision 4 6 11 14 30 ?_
  decide +kernel

theorem step24322 : Forces 16 158 17 [1,3,0,11,16,14,6,0,10,12,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step25645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25646⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25647⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25648⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24323 : Forces 16 158 17 [1,3,0,11,0,14,6,16,10,12,9,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step24324 : Forces 16 158 17 [1,3,0,11,0,14,6,0,10,12,9,16,8,5,2] [] Required := by
  refine collision 8 11 11 15 31 ?_
  decide +kernel

theorem step22477 : Forces 16 158 16 [1,3,0,11,0,14,6,0,10,12,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step24320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24321⟩, True.intro⟩, step24322⟩, True.intro⟩, True.intro⟩, step24323⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24324⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20455 : Forces 16 158 15 [1,3,0,11,0,14,6,0,10,12,9,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step22477
  decide +kernel

theorem step20456 : Forces 16 158 15 [1,3,0,11,0,0,6,14,10,12,9,0,8,5,2] [] Required := by
  refine priced 25 [(1,p 0x1f3d8b1ac50c6249a2394834518828c2),(1,p 0xf9ec58c6289a239482c518828c2),(1,p 0x7cc62c89e294824418820c2)] ?_
  decide +kernel

theorem step20457 : Forces 16 158 15 [1,3,0,11,0,0,6,0,10,12,9,14,8,5,2] [] Required := by
  refine collision 8 10 11 13 22 ?_
  decide +kernel

theorem step18140 : Forces 16 158 14 [1,3,0,11,0,0,6,0,10,12,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step20452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20453⟩, True.intro⟩, step20454⟩, step20455⟩, True.intro⟩, step20456⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20457⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13557 : Forces 16 158 13 [1,3,0,11,0,0,6,0,10,12,9,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18140
  decide +kernel

theorem step13558 : Forces 16 158 13 [1,3,0,11,0,0,6,0,10,0,9,12,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41caa6394834618830c2),(4,p 0x3662925ca41c9a2394834518828c2),(4,p 0x2e5a9254941c89e294824418820c2),(2,p 0x529421081a294a1c318818c2)] ?_
  decide +kernel

theorem step7865 : Forces 16 158 12 [1,3,0,11,0,0,6,0,10,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step13552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13553⟩, True.intro⟩, step13554⟩, step13555⟩, True.intro⟩, step13556⟩, True.intro⟩, step13557⟩, True.intro⟩, step13558⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13559 : Forces 16 158 13 [1,3,0,0,11,0,6,0,10,0,9,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41ca92628f34618830c2),(4,p 0x1f3d8b3662925ca41c990628f34518828c2),(4,p 0x1f318b2e5a9254941c88e628b24418820c2),(2,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step13560 : Forces 16 158 13 [1,3,12,0,11,0,6,0,10,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step13561 : Forces 16 158 13 [1,3,0,12,11,0,6,0,10,0,9,0,8,5,2] [] Required := by
  refine priced 10004 [(192,p 0xf9ec59f35492e5a0e54931441883c718838c2),(193,p 0xf9ec59b31492e5a0e4c8314398834518828c2),(577,p 0xf9ec5992d492e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step20458 : Forces 16 158 15 [1,3,0,0,11,12,6,0,10,0,9,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step20459 : Forces 16 158 15 [1,3,14,0,11,12,6,0,10,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step20460 : Forces 16 158 15 [1,3,0,14,11,12,6,0,10,0,9,0,8,5,2] [] Required := by
  refine priced 10006 [(253,p 0x7cf62cf9ea4972d0716830941442083c718838c2),(50,p 0x3e7b166cc524b96838a4184a0a34618830c2),(202,p 0x3e7b166cc524b948389418420a34618830c2),(354,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step20461 : Forces 16 158 15 [1,3,0,0,11,12,6,14,10,0,9,0,8,5,2] [] Required := by
  refine priced 5002 [(435,p 0x1f3d8b3662922d4814a38f2c518828c2),(217,p 0x318c14a5091c318818c2),(435,p 0x294a1218c6)] ?_
  decide +kernel

theorem step20462 : Forces 16 158 15 [1,3,0,0,11,12,6,0,10,14,9,0,8,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step20463 : Forces 16 158 15 [1,3,0,0,11,12,6,0,10,0,9,14,8,5,2] [] Required := by
  refine collision 4 7 11 15 29 ?_
  decide +kernel

theorem step18141 : Forces 16 158 14 [1,3,0,0,11,12,6,0,10,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step20458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20459⟩, step20460⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20461⟩, True.intro⟩, step20462⟩, True.intro⟩, step20463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13562 : Forces 16 158 13 [1,3,0,0,11,12,6,0,10,0,9,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18141
  decide +kernel

theorem step13563 : Forces 16 158 13 [1,3,0,0,11,0,6,12,10,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(144,p 0xf9ec59b314916a40b51ca9262913c618830c2),(144,p 0xf9ec59b314916a40b51c992628f34518828c2),(431,p 0xf9ec59b314916a40b51c992628f2c518828c2),(144,p 0xf9ec59b314916a40a51c990628f2c518828c2),(504,p 0x6318294a0c63091c318818c2)] ?_
  decide +kernel

theorem step20464 : Forces 16 158 15 [1,3,0,0,11,0,6,0,10,12,9,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125cb41ca92628f34618830c2),(4,p 0xf9ec58d62863125ca41c990628f34518828c2),(4,p 0x3e631654941c88e628b24418820c2),(2,p 0x631821080c63091c318818c2)] ?_
  decide +kernel

theorem step20465 : Forces 16 158 15 [1,3,14,0,11,0,6,0,10,12,9,0,8,5,2] [] Required := by
  refine priced 9998 [(833,p 0x7cf62c6b1431892e520e4c831478a41852082902),(834,p 0x318c1084073182108),(833,p 0x1084063182108)] ?_
  decide +kernel

theorem step20466 : Forces 16 158 15 [1,3,0,14,11,0,6,0,10,12,9,0,8,5,2] [] Required := by
  refine priced 10 [(1,p 0x3e7b16358a2e520e4c831439882c518828c2),(1,p 0x631818c6)] ?_
  decide +kernel

theorem step20467 : Forces 16 158 15 [1,3,0,0,11,14,6,0,10,12,9,0,8,5,2] [] Required := by
  refine collision 4 7 8 11 31 ?_
  decide +kernel

theorem step20468 : Forces 16 158 15 [1,3,0,0,11,0,6,14,10,12,9,0,8,5,2] [] Required := by
  refine priced 9998 [(769,p 0x1f3d8b1ac50c624990628f2c518828c2),(769,p 0xd63078c628b1c318818c2),(770,p 0x18c61218c6)] ?_
  decide +kernel

theorem step20469 : Forces 16 158 15 [1,3,0,0,11,0,6,0,10,12,9,14,8,5,2] [] Required := by
  refine collision 8 10 11 13 22 ?_
  decide +kernel

theorem step18142 : Forces 16 158 14 [1,3,0,0,11,0,6,0,10,12,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step20464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20465⟩, step20466⟩, True.intro⟩, step20467⟩, True.intro⟩, step20468⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20469⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13564 : Forces 16 158 13 [1,3,0,0,11,0,6,0,10,12,9,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18142
  decide +kernel

theorem step13565 : Forces 16 158 13 [1,3,0,0,11,0,6,0,10,0,9,12,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41ca92628f34618830c2),(4,p 0x3662925ca41c990628f34518828c2),(4,p 0x2e5a9254941c88e628b24418820c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step7866 : Forces 16 158 12 [1,3,0,0,11,0,6,0,10,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step13559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13560⟩, step13561⟩, True.intro⟩, step13562⟩, True.intro⟩, step13563⟩, True.intro⟩, step13564⟩, True.intro⟩, step13565⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13566 : Forces 16 158 13 [1,3,0,0,0,11,6,0,10,0,9,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x1f3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x1f318b2e5a9254941c420c3cb24418820c2),(2,p 0x18c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step13567 : Forces 16 158 13 [1,3,12,0,0,11,6,0,10,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step20470 : Forces 16 158 15 [1,3,0,12,0,11,6,0,10,0,9,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step20471 : Forces 16 158 15 [1,3,14,12,0,11,6,0,10,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step20472 : Forces 16 158 15 [1,3,0,12,14,11,6,0,10,0,9,0,8,5,2] [] Required := by
  refine priced 10006 [(253,p 0x7cf62cf9ea4972d0716830941442083c718838c2),(50,p 0x3e7b166cc524b96838a4184a0a34618830c2),(202,p 0x3e7b166cc524b948389418420a34618830c2),(354,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step20473 : Forces 16 158 15 [1,3,0,12,0,11,6,14,10,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3e7b1664b5245a9029472239482c518828c2),(278,p 0x3e7b1664b5245a9029471e314824418820c2),(278,p 0xb528294a1c318818c2),(555,p 0x5294)] ?_
  decide +kernel

theorem step24325 : Forces 16 158 17 [1,3,0,12,0,11,6,0,10,14,9,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e290626394834618830c2),(4,p 0x7cf62c6b1431892e520e250622394834518828c2),(4,p 0x1f318b2a4a0e21061e294824418820c2),(2,p 0x18c608420294a1c318818c2)] ?_
  decide +kernel

theorem step24326 : Forces 16 158 17 [1,3,16,12,0,11,6,0,10,14,9,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1f358b264a0e21061e2948),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step24327 : Forces 16 158 17 [1,3,0,12,16,11,6,0,10,14,9,0,8,5,2] [] Required := by
  refine collision 4 7 8 11 33 ?_
  decide +kernel

theorem step24328 : Forces 16 158 17 [1,3,0,12,0,11,6,16,10,14,9,0,8,5,2] [] Required := by
  refine collision 5 8 8 11 33 ?_
  decide +kernel

theorem step24329 : Forces 16 158 17 [1,3,0,12,0,11,6,0,10,14,9,16,8,5,2] [] Required := by
  refine collision 8 10 11 13 24 ?_
  decide +kernel

theorem step22478 : Forces 16 158 16 [1,3,0,12,0,11,6,0,10,14,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step24325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24326⟩, True.intro⟩, step24327⟩, True.intro⟩, True.intro⟩, step24328⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24329⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20474 : Forces 16 158 15 [1,3,0,12,0,11,6,0,10,14,9,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step22478
  decide +kernel

theorem step20475 : Forces 16 158 15 [1,3,0,12,0,11,6,0,10,0,9,14,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290626394834618830c2),(4,p 0x1b31492e520e250622394834518828c2),(4,p 0x172d492a4a0e21061e294824418820c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step18143 : Forces 16 158 14 [1,3,0,12,0,11,6,0,10,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step20470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20471⟩, True.intro⟩, step20472⟩, True.intro⟩, True.intro⟩, step20473⟩, True.intro⟩, step20474⟩, True.intro⟩, step20475⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13568 : Forces 16 158 13 [1,3,0,12,0,11,6,0,10,0,9,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18143
  decide +kernel

theorem step20476 : Forces 16 158 15 [1,3,0,0,12,11,6,0,10,0,9,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step20477 : Forces 16 158 15 [1,3,14,0,12,11,6,0,10,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step20478 : Forces 16 158 15 [1,3,0,14,12,11,6,0,10,0,9,0,8,5,2] [] Required := by
  refine priced 10006 [(253,p 0x7cf62cf9ea4972d0716830941442083c718838c2),(50,p 0x3e7b166cc524b96838a4184a0a34618830c2),(202,p 0x3e7b166cc524b948389418420a34618830c2),(354,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step20479 : Forces 16 158 15 [1,3,0,0,12,11,6,14,10,0,9,0,8,5,2] [] Required := by
  refine priced 5002 [(435,p 0x1f3d8b3662922d4814a38f2c518828c2),(217,p 0x318c14a5091c318818c2),(435,p 0x294a1218c6)] ?_
  decide +kernel

theorem step20480 : Forces 16 158 15 [1,3,0,0,12,11,6,0,10,14,9,0,8,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step20481 : Forces 16 158 15 [1,3,0,0,12,11,6,0,10,0,9,14,8,5,2] [] Required := by
  refine collision 4 7 11 15 29 ?_
  decide +kernel

theorem step18144 : Forces 16 158 14 [1,3,0,0,12,11,6,0,10,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step20476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20477⟩, step20478⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20479⟩, True.intro⟩, step20480⟩, True.intro⟩, step20481⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13569 : Forces 16 158 13 [1,3,0,0,12,11,6,0,10,0,9,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18144
  decide +kernel

theorem step13570 : Forces 16 158 13 [1,3,0,0,0,11,6,12,10,0,9,0,8,5,2] [] Required := by
  refine priced 10000 [(49,p 0xf9ec59f354916a40b51c528c4cf2c518828c2),(50,p 0x7cf62cd98a48b5205a8e4cf2c518828c2),(518,p 0x7cf62cc96a48b5205a8e4cf2c518828c2),(50,p 0x7cf62cc96a48b5205a8e4cf24418820c2),(49,p 0x7cf62cc96a48b520528e44b24418820c2),(642,p 0x3e63165cb52452903cb24418820c2)] ?_
  decide +kernel

theorem step13571 : Forces 16 158 13 [1,3,0,0,0,11,6,0,10,12,9,0,8,5,2] [] Required := by
  refine priced 99 [(4,p 0xf9ec58f6287b1264b41c5a0c4d13c718838c2),(2,p 0xf9ec58e62863125cb41c520c44f2c518828c2),(2,p 0x318c26420e2c91c318818c2),(5,p 0xc63042102c91c318818c2),(4,p 0x2108)] ?_
  decide +kernel

theorem step13572 : Forces 16 158 13 [1,3,0,0,0,11,6,0,10,0,9,12,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41c520c4cf34618830c2),(4,p 0x3662925ca41c4a0c44f34518828c2),(4,p 0x2e5a9254941c420c3cb24418820c2),(2,p 0xa52842102c91c318818c2)] ?_
  decide +kernel

theorem step7867 : Forces 16 158 12 [1,3,0,0,0,11,6,0,10,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step13566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13567⟩, step13568⟩, step13569⟩, True.intro⟩, True.intro⟩, step13570⟩, True.intro⟩, step13571⟩, True.intro⟩, step13572⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7868 : Forces 16 158 12 [1,3,0,0,0,0,6,11,10,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(278,p 0x1f3d8b3662922d4816a3954cf2c518828c2),(555,p 0x1f3d8b325a922d4816a39344f2c518828c2),(278,p 0xf98c5972d4914a4113cb24418820c2),(278,p 0x318c14a50d2c91c318818c2)] ?_
  decide +kernel

theorem step7869 : Forces 16 158 12 [1,3,0,0,0,0,6,0,10,11,9,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1f3d8b1ac50c624b96839344f2c518828c2),(834,p 0x318c10840f2c91c318818c2),(833,p 0x6962108)] ?_
  decide +kernel

theorem step7870 : Forces 16 158 12 [1,3,0,0,0,0,6,0,10,0,9,11,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524b9683954cf34618830c2),(4,p 0x6cc524b94839344f34518828c2),(4,p 0x5cb524a9283913cb24418820c2),(2,p 0x294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step3522 : Forces 16 158 11 [1,3,0,0,0,0,6,0,10,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step7863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7864⟩, step7865⟩, step7866⟩, step7867⟩, True.intro⟩, step7868⟩, True.intro⟩, step7869⟩, True.intro⟩, step7870⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3523 : Forces 16 158 11 [1,3,0,0,0,0,6,0,0,10,9,0,8,5,2] [] Required := by
  refine priced 9999 [(104,p 0x3e7b163d8a3ab9683954d13c718838c2),(155,p 0x3e7b163d8a32b96839544f34618830c2),(207,p 0x3e7b163d8a32b96839544f34518828c2),(156,p 0x3e7b163d8a32b96839344f34518828c2),(103,p 0x3e7b16358a2eb96839344f2c518828c2),(415,p 0x318c2a890838f2cb1c318818c2),(259,p 0x318c2a890838f2c91c318818c2)] ?_
  decide +kernel

theorem step3524 : Forces 16 158 11 [1,3,0,0,0,0,6,0,0,0,9,10,8,5,2] [] Required := by
  refine priced 118 [(4,p 0xfb2b9683954cf34618830c2),(4,p 0xdb2b94839344f34518828c2),(4,p 0xbaea9283913cb24418820c2),(2,p 0x2a990840d2c91c318818c2)] ?_
  decide +kernel

theorem step1427 : Forces 16 158 10 [1,3,0,0,0,0,6,0,0,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step3516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3517⟩, step3518⟩, step3519⟩, step3520⟩, True.intro⟩, step3521⟩, step3522⟩, step3523⟩, True.intro⟩, step3524⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1428 : Forces 16 158 10 [1,3,0,0,0,0,6,0,0,0,0,9,8,5,2] [] Required := by
  refine priced 10000 [(173,p 0x3efb6b96839544f34618830c2),(58,p 0x3eeb2b94839344f34518828c2),(174,p 0x3edb2b94839344f34518828c2),(173,p 0x3edaeb94839344f2c518828c2),(405,p 0x36baea9283913cd24418820c2),(404,p 0x2ebaa990838f34b1c318818c2),(87,p 0xbaa990840d2c91c318818c2),(144,p 0x1755321081a59218c6)] ?_
  decide +kernel

theorem step778 : Forces 16 158 9 [1,3,0,0,0,0,0,6,0,0,0,0,0,5,2] [8] Required := by
  refine priced 118 [(4,p 0x3efbefb25a505d54cf34618830c2),(4,p 0x3efbedb25a5055344f34518828c2),(4,p 0x3efb2bae52504d13cb24418820c2),(2,p 0xfb2baa4a523cd2c91c318818c2)] ?_
  decide +kernel

end Pure16L158
