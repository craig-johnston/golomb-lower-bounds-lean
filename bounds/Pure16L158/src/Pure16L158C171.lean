import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9890 : Forces 16 158 12 [1,3,0,0,0,9,0,10,0,0,6,0,8,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167d92d282e51cc4cf34618830c2),(4,p 0x3e7b166d92d282a49cc44f34518828c2),(4,p 0x3e63165d729282641cc3cb24418820c2),(2,p 0x63185494a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step9891 : Forces 16 158 12 [1,3,11,0,0,9,0,10,0,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 12 15 15 ?_
  decide +kernel

theorem step15847 : Forces 16 158 13 [1,3,0,11,0,9,0,10,0,0,6,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3ec96941728e626394834618830c2),(4,p 0x1f3d8b36c96941524e622394834518828c2),(4,p 0x1f318b2eb94941320e61e294824418820c2),(2,p 0xc630a92948739c294a1c318818c2)] ?_
  decide +kernel

theorem step15848 : Forces 16 158 13 [1,3,12,11,0,9,0,10,0,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step15849 : Forces 16 158 13 [1,3,0,11,12,9,0,10,0,0,6,0,8,5,2] [] Required := by
  refine priced 10002 [(34,p 0xf9ec59f64b4a0b94730939441c83c718838c2),(326,p 0xf9ec59f64b4a0b94730939439c834618830c2),(34,p 0xf9ec59b64b4a0a92730939439c834618830c2),(411,p 0xf9ec59b64b4a0a92730839439c834518828c2),(34,p 0xf9ec5995cb4a0a92730839439c834518828c2),(120,p 0x63185d325282239cc24418820c2)] ?_
  decide +kernel

theorem step15850 : Forces 16 158 13 [1,3,0,11,0,9,12,10,0,0,6,0,8,5,2] [] Required := by
  refine priced 10 [(1,p 0xf9ec59b5cb4a0524e25262239482c518828c2),(1,p 0x5494a418c6)] ?_
  decide +kernel

theorem step21204 : Forces 16 158 15 [1,3,0,11,0,9,0,10,12,0,6,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f314916a41728e626394834618830c2),(4,p 0xf9ec59b314916a41524e622394834518828c2),(4,p 0xf98c5972d4914a41320e61e294824418820c2),(2,p 0x318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step21205 : Forces 16 158 15 [1,3,14,11,0,9,0,10,12,0,6,0,8,5,2] [] Required := by
  refine priced 9996 [(370,p 0x7cf62cc96a48b520a9273111ca40c51862883142),(1111,p 0xf9ac5972d4914a41320e61a3148),(741,p 0x14a50739c294a)] ?_
  decide +kernel

theorem step21206 : Forces 16 158 15 [1,3,0,11,14,9,0,10,12,0,6,0,8,5,2] [] Required := by
  refine priced 9998 [(278,p 0x7cf62cf9aa48b520b94730939441c834618830c2),(555,p 0x7cf62cd98a48b520a92730939439c834618830c2),(278,p 0x5294)] ?_
  decide +kernel

theorem step21207 : Forces 16 158 15 [1,3,0,11,0,9,14,10,12,0,6,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3e7b1664b5245a9029472239482c518828c2),(278,p 0x1f3d8b325a922d481e31482c418820c2),(556,p 0xa52818c6),(833,p 0x5294)] ?_
  decide +kernel

theorem step24933 : Forces 16 158 17 [1,3,0,11,0,9,0,10,12,14,6,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x3e7b163d8a18c49728e626394834618830c2),(4,p 0x3e7b16358a18c49524e622394834518828c2),(4,p 0xf98c59320e61e294824418820c2),(2,p 0x18c60739c294a1c318818c2)] ?_
  decide +kernel

theorem step24934 : Forces 16 158 17 [1,3,16,11,0,9,0,10,12,14,6,0,8,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step24935 : Forces 16 158 17 [1,3,0,11,16,9,0,10,12,14,6,0,8,5,2] [] Required := by
  refine collision 3 6 7 10 36 ?_
  decide +kernel

theorem step24936 : Forces 16 158 17 [1,3,0,11,0,9,16,10,12,14,6,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step24937 : Forces 16 158 17 [1,3,0,11,0,9,0,10,12,14,6,16,8,5,2] [] Required := by
  refine collision 7 9 10 12 22 ?_
  decide +kernel

theorem step23125 : Forces 16 158 16 [1,3,0,11,0,9,0,10,12,14,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step24933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24934⟩, True.intro⟩, step24935⟩, True.intro⟩, step24936⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24937⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21208 : Forces 16 158 15 [1,3,0,11,0,9,0,10,12,14,6,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step23125
  decide +kernel

theorem step21209 : Forces 16 158 15 [1,3,0,11,0,9,0,10,12,0,6,14,8,5,2] [] Required := by
  refine collision 7 9 11 13 22 ?_
  decide +kernel

theorem step19541 : Forces 16 158 14 [1,3,0,11,0,9,0,10,12,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step21204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21205⟩, True.intro⟩, step21206⟩, True.intro⟩, step21207⟩, True.intro⟩, True.intro⟩, step21208⟩, True.intro⟩, step21209⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15851 : Forces 16 158 13 [1,3,0,11,0,9,0,10,12,0,6,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step19541
  decide +kernel

theorem step15852 : Forces 16 158 13 [1,3,0,11,0,9,0,10,0,12,6,0,8,5,2] [] Required := by
  refine priced 10002 [(245,p 0xf9ec58f628c96941728e622414834618830c2),(408,p 0xf9ec58f628c96941728e622394834618830c2),(82,p 0xf9ec58c628b96941324e61e31482c418820c2),(245,p 0x6cc62cb94941320e61a294824418820c2),(40,p 0xc6304a52447398294a1c318818c2)] ?_
  decide +kernel

theorem step15853 : Forces 16 158 13 [1,3,0,11,0,9,0,10,0,0,6,12,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x3ec96941728e626394834618830c2),(4,p 0x36c96941524e622394834518828c2),(4,p 0x2eb94941320e61e294824418820c2),(2,p 0xa92948739c294a1c318818c2)] ?_
  decide +kernel

theorem step9892 : Forces 16 158 12 [1,3,0,11,0,9,0,10,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step15847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15848⟩, True.intro⟩, step15849⟩, True.intro⟩, step15850⟩, True.intro⟩, step15851⟩, step15852⟩, True.intro⟩, step15853⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9893 : Forces 16 158 12 [1,3,0,0,11,9,0,10,0,0,6,0,8,5,2] [] Required := by
  refine priced 99 [(5,p 0x1f3d8b3ec96941728e612728f34618830c2),(1,p 0x1f3d8b36c96941524e612728f34618830c2),(2,p 0x1f3d8b32b96941324e610728d2c518828c2),(2,p 0xc98c5974c94a088e73091c318818c2),(1,p 0x631855325280e73891c318818c2)] ?_
  decide +kernel

theorem step9894 : Forces 16 158 12 [1,3,0,0,0,9,11,10,0,0,6,0,8,5,2] [] Required := by
  refine priced 10003 [(122,p 0x1f3d8b3ec96940b49c5a4c4d134618830c2),(122,p 0x1f3d8b36b96940a49c4a4c44f2c518828c2),(244,p 0x1f3d8b32b96940a49c4a4c44f2c518828c2),(488,p 0x1f3d8b32b96940a49c4a4c44f2c418820c2),(609,p 0x318c2e4a522c91c318818c2)] ?_
  decide +kernel

theorem step15854 : Forces 16 158 13 [1,3,0,0,0,9,0,10,11,0,6,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62922d482e51cc4cf34618830c2),(4,p 0x1f3d8b3662922d482a49cc44f34518828c2),(4,p 0x1f318b2e5a9229482641cc3cb24418820c2),(2,p 0x18c60a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step15855 : Forces 16 158 13 [1,3,12,0,0,9,0,10,11,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step21210 : Forces 16 158 15 [1,3,0,12,0,9,0,10,11,0,6,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f314916a41728e626394834618830c2),(4,p 0xf9ec59b314916a41524e622394834518828c2),(4,p 0xf98c5972d4914a41320e61e294824418820c2),(2,p 0x318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step21211 : Forces 16 158 15 [1,3,14,12,0,9,0,10,11,0,6,0,8,5,2] [] Required := by
  refine priced 9996 [(370,p 0x7cf62cc96a48b520a9273111ca40c51862883142),(1111,p 0xf9ac5972d4914a41320e61a3148),(741,p 0x14a50739c294a)] ?_
  decide +kernel

theorem step21212 : Forces 16 158 15 [1,3,0,12,14,9,0,10,11,0,6,0,8,5,2] [] Required := by
  refine priced 9998 [(278,p 0x7cf62cf9aa48b520b94730939441c834618830c2),(555,p 0x7cf62cd98a48b520a92730939439c834618830c2),(278,p 0x5294)] ?_
  decide +kernel

theorem step21213 : Forces 16 158 15 [1,3,0,12,0,9,14,10,11,0,6,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3e7b1664b5245a9029472239482c518828c2),(278,p 0x1f3d8b325a922d481e31482c418820c2),(556,p 0xa52818c6),(833,p 0x5294)] ?_
  decide +kernel

theorem step24938 : Forces 16 158 17 [1,3,0,12,0,9,0,10,11,14,6,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x3e7b163d8a18c49728e626394834618830c2),(4,p 0x3e7b16358a18c49524e622394834518828c2),(4,p 0xf98c59320e61e294824418820c2),(2,p 0x18c60739c294a1c318818c2)] ?_
  decide +kernel

theorem step24939 : Forces 16 158 17 [1,3,16,12,0,9,0,10,11,14,6,0,8,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step24940 : Forces 16 158 17 [1,3,0,12,16,9,0,10,11,14,6,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step24941 : Forces 16 158 17 [1,3,0,12,0,9,16,10,11,14,6,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step24942 : Forces 16 158 17 [1,3,0,12,0,9,0,10,11,14,6,16,8,5,2] [] Required := by
  refine collision 8 11 11 15 31 ?_
  decide +kernel

theorem step23126 : Forces 16 158 16 [1,3,0,12,0,9,0,10,11,14,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step24938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24939⟩, True.intro⟩, step24940⟩, True.intro⟩, step24941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24942⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21214 : Forces 16 158 15 [1,3,0,12,0,9,0,10,11,14,6,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step23126
  decide +kernel

theorem step21215 : Forces 16 158 15 [1,3,0,12,0,9,0,10,11,0,6,14,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f314916a41728e626394834618830c2),(4,p 0x1b314916a41524e622394834518828c2),(4,p 0x172d4914a41320e61e294824418820c2),(2,p 0x14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step19542 : Forces 16 158 14 [1,3,0,12,0,9,0,10,11,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step21210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21211⟩, True.intro⟩, step21212⟩, True.intro⟩, step21213⟩, True.intro⟩, True.intro⟩, step21214⟩, True.intro⟩, step21215⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15856 : Forces 16 158 13 [1,3,0,12,0,9,0,10,11,0,6,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step19542
  decide +kernel

theorem step15857 : Forces 16 158 13 [1,3,0,0,12,9,0,10,11,0,6,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step15858 : Forces 16 158 13 [1,3,0,0,0,9,12,10,11,0,6,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step15859 : Forces 16 158 13 [1,3,0,0,0,9,0,10,11,12,6,0,8,5,2] [] Required := by
  refine priced 10004 [(333,p 0xf9ec58f6286b1231882e59cc4cf34618830c2),(334,p 0x7cf62c7b1431892e51cc4cf34618830c2),(166,p 0x318c2239cc2c91c318818c2),(500,p 0xc63039ce2c91c318818c2)] ?_
  decide +kernel

theorem step15860 : Forces 16 158 13 [1,3,0,0,0,9,0,10,11,0,6,12,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62922d482e51cc4cf34618830c2),(4,p 0x3662922d482a49cc44f34518828c2),(4,p 0x2e5a9229482641cc3cb24418820c2),(2,p 0xa52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step9895 : Forces 16 158 12 [1,3,0,0,0,9,0,10,11,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step15854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15855⟩, step15856⟩, step15857⟩, True.intro⟩, step15858⟩, True.intro⟩, True.intro⟩, step15859⟩, True.intro⟩, step15860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9896 : Forces 16 158 12 [1,3,0,0,0,9,0,10,0,11,6,0,8,5,2] [] Required := by
  refine priced 10003 [(94,p 0x1f3d8b1ec51b31282e59cc4d134618830c2),(425,p 0x1f3d8b1ec5192d282e51cc44f34618830c2),(236,p 0x1f3d8b1ec5192d282e51cc44f34518828c2),(94,p 0x1325282239cc2c91c318818c2),(377,p 0x94a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step9897 : Forces 16 158 12 [1,3,0,0,0,9,0,10,0,0,6,11,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x7d92d282e51cc4cf34618830c2),(4,p 0x6d92d282a49cc44f34518828c2),(4,p 0x5d729282641cc3cb24418820c2),(2,p 0x5494a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step4538 : Forces 16 158 11 [1,3,0,0,0,9,0,10,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step9890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9891⟩, step9892⟩, step9893⟩, True.intro⟩, step9894⟩, True.intro⟩, step9895⟩, step9896⟩, True.intro⟩, step9897⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9898 : Forces 16 158 12 [1,3,0,0,0,9,0,0,10,0,6,0,8,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524bae51cc4cf34618830c2),(4,p 0x3e7b166cc524baa49cc44f34518828c2),(4,p 0x3e63165cb524aa641cc3cb24418820c2),(2,p 0x6318294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step9899 : Forces 16 158 12 [1,3,11,0,0,9,0,0,10,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 12 15 15 ?_
  decide +kernel

theorem step15861 : Forces 16 158 13 [1,3,0,11,0,9,0,0,10,0,6,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925d728e626394834618830c2),(4,p 0x1f3d8b3662925d524e622394834518828c2),(4,p 0x1f318b2e5a9255320e61e294824418820c2),(2,p 0xc630529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step15862 : Forces 16 158 13 [1,3,12,11,0,9,0,0,10,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step15863 : Forces 16 158 13 [1,3,0,11,12,9,0,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 68 [(3,p 0xf9ec59f31492eb94730939439c834618830c2),(1,p 0xf9ec59b31492ea92730839439c834618830c2),(1,p 0xf9ec59b31492ea92730839439c834518828c2),(1,p 0xf9cc5972d492e992730839439c834518828c2)] ?_
  decide +kernel

theorem step21216 : Forces 16 158 15 [1,3,0,11,0,9,12,0,10,0,6,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step21217 : Forces 16 158 15 [1,3,14,11,0,9,12,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a508420294a)] ?_
  decide +kernel

theorem step21218 : Forces 16 158 15 [1,3,0,11,14,9,12,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 9999 [(208,p 0x7cf62cf9ea4972d0714830941442083c718838c2),(209,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(416,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step24943 : Forces 16 158 17 [1,3,0,11,0,9,12,14,10,0,6,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a48b5205a8e294626394834618830c2),(4,p 0x3e7b166cc5245a90294722394834518828c2),(4,p 0x1f318b2e5a9229481e294824418820c2),(2,p 0x18c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step24944 : Forces 16 158 17 [1,3,16,11,0,9,12,14,10,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0xf9ec5992d4916a40f1ca40a51852882942)] ?_
  decide +kernel

theorem step24945 : Forces 16 158 17 [1,3,0,11,16,9,12,14,10,0,6,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 36 ?_
  decide +kernel

theorem step24946 : Forces 16 158 17 [1,3,0,11,0,9,12,14,10,16,6,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step24947 : Forces 16 158 17 [1,3,0,11,0,9,12,14,10,0,6,16,8,5,2] [] Required := by
  refine collision 7 9 11 13 24 ?_
  decide +kernel

theorem step23127 : Forces 16 158 16 [1,3,0,11,0,9,12,14,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step24943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24944⟩, True.intro⟩, step24945⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24946⟩, True.intro⟩, step24947⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21219 : Forces 16 158 15 [1,3,0,11,0,9,12,14,10,0,6,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step23127
  decide +kernel

theorem step24948 : Forces 16 158 17 [1,3,0,11,0,9,12,0,10,14,6,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e290626394834618830c2),(4,p 0x7cf62c6b1431892e520e250622394834518828c2),(4,p 0x1f318b2a4a0e21061e294824418820c2),(2,p 0x18c608420294a1c318818c2)] ?_
  decide +kernel

theorem step24949 : Forces 16 158 17 [1,3,16,11,0,9,12,0,10,14,6,0,8,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step24950 : Forces 16 158 17 [1,3,0,11,16,9,12,0,10,14,6,0,8,5,2] [] Required := by
  refine priced 9997 [(714,p 0x1f3d8b1ec50d624b96838a4184a0a34618830c2),(715,p 0x842018c6),(714,p 0x18c6)] ?_
  decide +kernel

theorem step25888 : Forces 16 158 18 [1,3,0,11,0,9,12,16,10,14,6,0,8,5,2] [17] Required := by
  refine priced 118 [(4,p 0x7cf62c7b14318926394834618830c2),(4,p 0x7cf62c6b14318922394834518828c2),(4,p 0x1f318b1e294824418820c2),(2,p 0xc630294a1c318818c2)] ?_
  decide +kernel

theorem step25889 : Forces 16 158 18 [1,3,17,11,0,9,12,16,10,14,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step25890 : Forces 16 158 18 [1,3,0,11,17,9,12,16,10,14,6,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step25891 : Forces 16 158 18 [1,3,0,11,0,9,12,16,10,14,6,17,8,5,2] [] Required := by
  refine collision 8 11 11 14 30 ?_
  decide +kernel

theorem step24951 : Forces 16 158 17 [1,3,0,11,0,9,12,16,10,14,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step25888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25889⟩, True.intro⟩, step25890⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25891⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24952 : Forces 16 158 17 [1,3,0,11,0,9,12,0,10,14,6,16,8,5,2] [] Required := by
  refine collision 8 10 11 13 24 ?_
  decide +kernel

theorem step23128 : Forces 16 158 16 [1,3,0,11,0,9,12,0,10,14,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step24948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24949⟩, True.intro⟩, step24950⟩, True.intro⟩, True.intro⟩, step24951⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24952⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21220 : Forces 16 158 15 [1,3,0,11,0,9,12,0,10,14,6,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step23128
  decide +kernel

theorem step21221 : Forces 16 158 15 [1,3,0,11,0,9,12,0,10,0,6,14,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290626394834618830c2),(4,p 0x1b31492e520e250622394834518828c2),(4,p 0x172d492a4a0e21061e294824418820c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step19543 : Forces 16 158 14 [1,3,0,11,0,9,12,0,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step21216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21217⟩, True.intro⟩, step21218⟩, True.intro⟩, True.intro⟩, step21219⟩, True.intro⟩, step21220⟩, True.intro⟩, step21221⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15864 : Forces 16 158 13 [1,3,0,11,0,9,12,0,10,0,6,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step19543
  decide +kernel

theorem step21222 : Forces 16 158 15 [1,3,0,11,0,9,0,12,10,0,6,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f314916a41728e626394834618830c2),(4,p 0xf9ec59b314916a41524e622394834518828c2),(4,p 0xf98c5972d4914a41320e61e294824418820c2),(2,p 0x318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step21223 : Forces 16 158 15 [1,3,14,11,0,9,0,12,10,0,6,0,8,5,2] [] Required := by
  refine priced 9996 [(370,p 0x7cf62cc96a48b520a9273111ca40c51862883142),(1111,p 0xf9ac5972d4914a41320e61a3148),(741,p 0x14a50739c294a)] ?_
  decide +kernel

theorem step21224 : Forces 16 158 15 [1,3,0,11,14,9,0,12,10,0,6,0,8,5,2] [] Required := by
  refine priced 9998 [(278,p 0x7cf62cf9aa48b520b94730939441c834618830c2),(555,p 0x7cf62cd98a48b520a92730939439c834618830c2),(278,p 0x5294)] ?_
  decide +kernel

theorem step24953 : Forces 16 158 17 [1,3,0,11,0,9,14,12,10,0,6,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a48b5205a8e294626394834618830c2),(4,p 0x3e7b166cc5245a90294722394834518828c2),(4,p 0x1f318b2e5a9229481e294824418820c2),(2,p 0x18c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step24954 : Forces 16 158 17 [1,3,16,11,0,9,14,12,10,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0xf9ec5992d4916a40f1ca40a51852882942)] ?_
  decide +kernel

theorem step24955 : Forces 16 158 17 [1,3,0,11,16,9,14,12,10,0,6,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 36 ?_
  decide +kernel

theorem step24956 : Forces 16 158 17 [1,3,0,11,0,9,14,12,10,16,6,0,8,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step24957 : Forces 16 158 17 [1,3,0,11,0,9,14,12,10,0,6,16,8,5,2] [] Required := by
  refine collision 5 8 10 14 35 ?_
  decide +kernel

theorem step23129 : Forces 16 158 16 [1,3,0,11,0,9,14,12,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step24953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24954⟩, True.intro⟩, step24955⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24956⟩, True.intro⟩, step24957⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21225 : Forces 16 158 15 [1,3,0,11,0,9,14,12,10,0,6,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step23129
  decide +kernel

theorem step24958 : Forces 16 158 17 [1,3,0,11,0,9,0,12,10,14,6,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x3e7b163d8a18c49728e626394834618830c2),(4,p 0x3e7b16358a18c49524e622394834518828c2),(4,p 0xf98c59320e61e294824418820c2),(2,p 0x18c60739c294a1c318818c2)] ?_
  decide +kernel

theorem step24959 : Forces 16 158 17 [1,3,16,11,0,9,0,12,10,14,6,0,8,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step24960 : Forces 16 158 17 [1,3,0,11,16,9,0,12,10,14,6,0,8,5,2] [] Required := by
  refine collision 3 6 7 10 36 ?_
  decide +kernel

theorem step25892 : Forces 16 158 18 [1,3,0,11,0,9,16,12,10,14,6,0,8,5,2] [17] Required := by
  refine priced 118 [(4,p 0x7cf62c7b14318926394834618830c2),(4,p 0x7cf62c6b14318922394834518828c2),(4,p 0x1f318b1e294824418820c2),(2,p 0xc630294a1c318818c2)] ?_
  decide +kernel

theorem step25893 : Forces 16 158 18 [1,3,17,11,0,9,16,12,10,14,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step25894 : Forces 16 158 18 [1,3,0,11,17,9,16,12,10,14,6,0,8,5,2] [] Required := by
  refine collision 4 7 7 11 42 ?_
  decide +kernel

theorem step25895 : Forces 16 158 18 [1,3,0,11,0,9,16,12,10,14,6,17,8,5,2] [] Required := by
  refine collision 8 11 11 14 30 ?_
  decide +kernel

theorem step24961 : Forces 16 158 17 [1,3,0,11,0,9,16,12,10,14,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step25892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25893⟩, True.intro⟩, step25894⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25895⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24962 : Forces 16 158 17 [1,3,0,11,0,9,0,12,10,14,6,16,8,5,2] [] Required := by
  refine collision 8 10 11 13 24 ?_
  decide +kernel

theorem step23130 : Forces 16 158 16 [1,3,0,11,0,9,0,12,10,14,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step24958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24959⟩, True.intro⟩, step24960⟩, True.intro⟩, step24961⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24962⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21226 : Forces 16 158 15 [1,3,0,11,0,9,0,12,10,14,6,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step23130
  decide +kernel

theorem step21227 : Forces 16 158 15 [1,3,0,11,0,9,0,12,10,0,6,14,8,5,2] [] Required := by
  refine collision 7 9 11 13 22 ?_
  decide +kernel

theorem step19544 : Forces 16 158 14 [1,3,0,11,0,9,0,12,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step21222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21223⟩, True.intro⟩, step21224⟩, True.intro⟩, step21225⟩, True.intro⟩, True.intro⟩, step21226⟩, True.intro⟩, step21227⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15865 : Forces 16 158 13 [1,3,0,11,0,9,0,12,10,0,6,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step19544
  decide +kernel

theorem step15866 : Forces 16 158 13 [1,3,0,11,0,9,0,0,10,12,6,0,8,5,2] [] Required := by
  refine priced 10002 [(175,p 0xf9ec58f6286b125d72ce626394834618830c2),(351,p 0xf9ec58f6286b125d72ce622394834618830c2),(176,p 0xf9ec58f62863125d728e622394834618830c2),(175,p 0x3263164d11ce61a294824418820c2),(176,p 0x133c7398294a1c318818c2)] ?_
  decide +kernel

theorem step15867 : Forces 16 158 13 [1,3,0,11,0,9,0,0,10,0,6,12,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925d728e626394834618830c2),(4,p 0x3662925d524e622394834518828c2),(4,p 0x2e5a9255320e61e294824418820c2),(2,p 0x529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step9900 : Forces 16 158 12 [1,3,0,11,0,9,0,0,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step15861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15862⟩, True.intro⟩, step15863⟩, True.intro⟩, step15864⟩, step15865⟩, True.intro⟩, step15866⟩, True.intro⟩, step15867⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9901 : Forces 16 158 12 [1,3,0,0,11,9,0,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 10001 [(417,p 0x1f3d8b3e6a925d728e612728f34618830c2),(416,p 0x1f3d8b325a925d324e610728f2c518828c2),(417,p 0x63182d4a2678e73091c318818c2)] ?_
  decide +kernel

theorem step15868 : Forces 16 158 13 [1,3,0,0,0,9,11,0,10,0,6,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x1f3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x1f318b2e5a9254941c420c3cb24418820c2),(2,p 0x18c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step15869 : Forces 16 158 13 [1,3,12,0,0,9,11,0,10,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step21228 : Forces 16 158 15 [1,3,0,12,0,9,11,0,10,0,6,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step21229 : Forces 16 158 15 [1,3,14,12,0,9,11,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a508420294a)] ?_
  decide +kernel

theorem step21230 : Forces 16 158 15 [1,3,0,12,14,9,11,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 9999 [(208,p 0x7cf62cf9ea4972d0714830941442083c718838c2),(209,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(416,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step24963 : Forces 16 158 17 [1,3,0,12,0,9,11,14,10,0,6,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a48b5205a8e294626394834618830c2),(4,p 0x3e7b166cc5245a90294722394834518828c2),(4,p 0x1f318b2e5a9229481e294824418820c2),(2,p 0x18c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step24964 : Forces 16 158 17 [1,3,16,12,0,9,11,14,10,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step24965 : Forces 16 158 17 [1,3,0,12,16,9,11,14,10,0,6,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 25 ?_
  decide +kernel

theorem step25896 : Forces 16 158 18 [1,3,0,12,0,9,11,14,10,16,6,0,8,5,2] [17] Required := by
  refine priced 118 [(4,p 0x7cf62c7b14318926394834618830c2),(4,p 0x7cf62c6b14318922394834518828c2),(4,p 0x1f318b1e294824418820c2),(2,p 0xc630294a1c318818c2)] ?_
  decide +kernel

theorem step25897 : Forces 16 158 18 [1,3,17,12,0,9,11,14,10,16,6,0,8,5,2] [] Required := by
  refine collision 1 4 8 11 32 ?_
  decide +kernel

theorem step25898 : Forces 16 158 18 [1,3,0,12,17,9,11,14,10,16,6,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step25899 : Forces 16 158 18 [1,3,0,12,0,9,11,14,10,16,6,17,8,5,2] [] Required := by
  refine collision 8 11 11 15 32 ?_
  decide +kernel

theorem step24966 : Forces 16 158 17 [1,3,0,12,0,9,11,14,10,16,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step25896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25897⟩, True.intro⟩, step25898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25899⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24967 : Forces 16 158 17 [1,3,0,12,0,9,11,14,10,0,6,16,8,5,2] [] Required := by
  refine collision 7 9 11 13 24 ?_
  decide +kernel

theorem step23131 : Forces 16 158 16 [1,3,0,12,0,9,11,14,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step24963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24964⟩, True.intro⟩, step24965⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24966⟩, True.intro⟩, step24967⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21231 : Forces 16 158 15 [1,3,0,12,0,9,11,14,10,0,6,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step23131
  decide +kernel

theorem step21232 : Forces 16 158 15 [1,3,0,12,0,9,11,0,10,14,6,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step21233 : Forces 16 158 15 [1,3,0,12,0,9,11,0,10,0,6,14,8,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step19545 : Forces 16 158 14 [1,3,0,12,0,9,11,0,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step21228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21229⟩, True.intro⟩, step21230⟩, True.intro⟩, True.intro⟩, step21231⟩, True.intro⟩, step21232⟩, True.intro⟩, step21233⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15870 : Forces 16 158 13 [1,3,0,12,0,9,11,0,10,0,6,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step19545
  decide +kernel

theorem step21234 : Forces 16 158 15 [1,3,0,0,12,9,11,0,10,0,6,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step21235 : Forces 16 158 15 [1,3,14,0,12,9,11,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step21236 : Forces 16 158 15 [1,3,0,14,12,9,11,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 9999 [(208,p 0x7cf62cf9ea4972d0714830941442083c718838c2),(209,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(416,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step21237 : Forces 16 158 15 [1,3,0,0,12,9,11,14,10,0,6,0,8,5,2] [] Required := by
  refine priced 10005 [(457,p 0x3e7b167cc5245a902d4714a30f34618830c2),(274,p 0xf9ec5992d4916a40f2c518828c2),(137,p 0xf9ec5992d4916a40d2c418820c2),(365,p 0x318c16a5091c318818c2)] ?_
  decide +kernel

theorem step21238 : Forces 16 158 15 [1,3,0,0,12,9,11,0,10,14,6,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step21239 : Forces 16 158 15 [1,3,0,0,12,9,11,0,10,0,6,14,8,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step19546 : Forces 16 158 14 [1,3,0,0,12,9,11,0,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step21234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21235⟩, step21236⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21237⟩, True.intro⟩, step21238⟩, True.intro⟩, step21239⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15871 : Forces 16 158 13 [1,3,0,0,12,9,11,0,10,0,6,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step19546
  decide +kernel

theorem step15872 : Forces 16 158 13 [1,3,0,0,0,9,11,12,10,0,6,0,8,5,2] [] Required := by
  refine priced 10001 [(128,p 0xf9ec59f354916a40b51c5a8c4d134618830c2),(513,p 0x7cf62cc96a48b520528e44f2c518828c2),(385,p 0x3e7b165cb5245a903cd24418820c2),(512,p 0x318c2e52923491c318818c2),(257,p 0x2108)] ?_
  decide +kernel

theorem step15873 : Forces 16 158 13 [1,3,0,0,0,9,11,0,10,12,6,0,8,5,2] [] Required := by
  refine priced 9999 [(215,p 0xf9ec58f6287b1264b41c5a0c4d134618830c2),(430,p 0xf9ec58f62863125cb41c520c4cf34618830c2),(108,p 0x318c26420e2c91c318818c2),(645,p 0xc63042102c91c318818c2)] ?_
  decide +kernel

theorem step15874 : Forces 16 158 13 [1,3,0,0,0,9,11,0,10,0,6,12,8,5,2] [] Required := by
  refine collision 5 7 11 13 20 ?_
  decide +kernel

theorem step9902 : Forces 16 158 12 [1,3,0,0,0,9,11,0,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step15868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15869⟩, step15870⟩, step15871⟩, True.intro⟩, True.intro⟩, step15872⟩, True.intro⟩, step15873⟩, True.intro⟩, step15874⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15875 : Forces 16 158 13 [1,3,0,0,0,9,0,11,10,0,6,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62922d482e51cc4cf34618830c2),(4,p 0x1f3d8b3662922d482a49cc44f34518828c2),(4,p 0x1f318b2e5a9229482641cc3cb24418820c2),(2,p 0x18c60a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step15876 : Forces 16 158 13 [1,3,12,0,0,9,0,11,10,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step21240 : Forces 16 158 15 [1,3,0,12,0,9,0,11,10,0,6,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f314916a41728e626394834618830c2),(4,p 0xf9ec59b314916a41524e622394834518828c2),(4,p 0xf98c5972d4914a41320e61e294824418820c2),(2,p 0x318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step21241 : Forces 16 158 15 [1,3,14,12,0,9,0,11,10,0,6,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a50739c294a)] ?_
  decide +kernel

theorem step21242 : Forces 16 158 15 [1,3,0,12,14,9,0,11,10,0,6,0,8,5,2] [] Required := by
  refine priced 9998 [(278,p 0x7cf62cf9aa48b520b94730939441c834618830c2),(555,p 0x7cf62cd98a48b520a92730939439c834618830c2),(278,p 0x5294)] ?_
  decide +kernel

theorem step24968 : Forces 16 158 17 [1,3,0,12,0,9,14,11,10,0,6,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a48b5205a8e294626394834618830c2),(4,p 0x3e7b166cc5245a90294722394834518828c2),(4,p 0x1f318b2e5a9229481e294824418820c2),(2,p 0x18c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step24969 : Forces 16 158 17 [1,3,16,12,0,9,14,11,10,0,6,0,8,5,2] [] Required := by
  refine priced 8 [(1,p 0x3e7b165cb5245a903c62902946),(2,p 0xa528294a)] ?_
  decide +kernel

theorem step24970 : Forces 16 158 17 [1,3,0,12,16,9,14,11,10,0,6,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 25 ?_
  decide +kernel

theorem step25900 : Forces 16 158 18 [1,3,0,12,0,9,14,11,10,16,6,0,8,5,2] [17] Required := by
  refine priced 118 [(4,p 0x7cf62c7b14318926394834618830c2),(4,p 0x7cf62c6b14318922394834518828c2),(4,p 0x1f318b1e294824418820c2),(2,p 0xc630294a1c318818c2)] ?_
  decide +kernel

theorem step25901 : Forces 16 158 18 [1,3,17,12,0,9,14,11,10,16,6,0,8,5,2] [] Required := by
  refine collision 1 4 8 11 32 ?_
  decide +kernel

theorem step25902 : Forces 16 158 18 [1,3,0,12,17,9,14,11,10,16,6,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step25903 : Forces 16 158 18 [1,3,0,12,0,9,14,11,10,16,6,17,8,5,2] [] Required := by
  refine collision 8 11 11 15 32 ?_
  decide +kernel

theorem step24971 : Forces 16 158 17 [1,3,0,12,0,9,14,11,10,16,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step25900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25901⟩, True.intro⟩, step25902⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25903⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24972 : Forces 16 158 17 [1,3,0,12,0,9,14,11,10,0,6,16,8,5,2] [] Required := by
  refine collision 6 9 10 14 35 ?_
  decide +kernel

theorem step23132 : Forces 16 158 16 [1,3,0,12,0,9,14,11,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step24968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24969⟩, True.intro⟩, step24970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24971⟩, True.intro⟩, step24972⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21243 : Forces 16 158 15 [1,3,0,12,0,9,14,11,10,0,6,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step23132
  decide +kernel

theorem step24973 : Forces 16 158 17 [1,3,0,12,0,9,0,11,10,14,6,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x3e7b163d8a18c49728e626394834618830c2),(4,p 0x3e7b16358a18c49524e622394834518828c2),(4,p 0xf98c59320e61e294824418820c2),(2,p 0x18c60739c294a1c318818c2)] ?_
  decide +kernel

theorem step24974 : Forces 16 158 17 [1,3,16,12,0,9,0,11,10,14,6,0,8,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step24975 : Forces 16 158 17 [1,3,0,12,16,9,0,11,10,14,6,0,8,5,2] [] Required := by
  refine priced 10004 [(541,p 0x1f3d8b1ec50d624b94730939439c834618830c2),(270,p 0x7cf62c63144c939839ca2c518828c2),(1081,p 0x739c18c6)] ?_
  decide +kernel

theorem step24976 : Forces 16 158 17 [1,3,0,12,0,9,16,11,10,14,6,0,8,5,2] [] Required := by
  refine priced 9997 [(238,p 0xf9ec58f6286b12318826414834618830c2),(714,p 0x3e7b16318a1e31482c418820c2),(2143,p 0x529418c6)] ?_
  decide +kernel

theorem step24977 : Forces 16 158 17 [1,3,0,12,0,9,0,11,10,14,6,16,8,5,2] [] Required := by
  refine collision 8 10 11 13 24 ?_
  decide +kernel

theorem step23133 : Forces 16 158 16 [1,3,0,12,0,9,0,11,10,14,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step24973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24974⟩, True.intro⟩, step24975⟩, True.intro⟩, step24976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24977⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21244 : Forces 16 158 15 [1,3,0,12,0,9,0,11,10,14,6,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step23133
  decide +kernel

theorem step21245 : Forces 16 158 15 [1,3,0,12,0,9,0,11,10,0,6,14,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f314916a41728e626394834618830c2),(4,p 0x1b314916a41524e622394834518828c2),(4,p 0x172d4914a41320e61e294824418820c2),(2,p 0x14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step19547 : Forces 16 158 14 [1,3,0,12,0,9,0,11,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step21240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21241⟩, True.intro⟩, step21242⟩, True.intro⟩, step21243⟩, True.intro⟩, True.intro⟩, step21244⟩, True.intro⟩, step21245⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15877 : Forces 16 158 13 [1,3,0,12,0,9,0,11,10,0,6,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step19547
  decide +kernel

theorem step15878 : Forces 16 158 13 [1,3,0,0,12,9,0,11,10,0,6,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step15879 : Forces 16 158 13 [1,3,0,0,0,9,12,11,10,0,6,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step15880 : Forces 16 158 13 [1,3,0,0,0,9,0,11,10,12,6,0,8,5,2] [] Required := by
  refine priced 10004 [(333,p 0xf9ec58f6286b1231882e59cc4cf34618830c2),(334,p 0x7cf62c7b1431892e51cc4cf34618830c2),(166,p 0x318c2239cc2c91c318818c2),(500,p 0xc63039ce2c91c318818c2)] ?_
  decide +kernel

theorem step15881 : Forces 16 158 13 [1,3,0,0,0,9,0,11,10,0,6,12,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62922d482e51cc4cf34618830c2),(4,p 0x3662922d482a49cc44f34518828c2),(4,p 0x2e5a9229482641cc3cb24418820c2),(2,p 0xa52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step9903 : Forces 16 158 12 [1,3,0,0,0,9,0,11,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step15875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15876⟩, step15877⟩, step15878⟩, True.intro⟩, step15879⟩, True.intro⟩, True.intro⟩, step15880⟩, True.intro⟩, step15881⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9904 : Forces 16 158 12 [1,3,0,0,0,9,0,0,10,11,6,0,8,5,2] [] Required := by
  refine priced 9999 [(256,p 0x1f3d8b1ec50f624cae59cc4d134618830c2),(385,p 0x1f3d8b1ec50c624bae51cc4cf34618830c2),(128,p 0xc63099e39cc2c91c318818c2),(513,p 0x318c2239ce2c91c318818c2),(128,p 0x2239ce2c91c318818c2),(257,p 0x739c2108)] ?_
  decide +kernel

theorem step9905 : Forces 16 158 12 [1,3,0,0,0,9,0,0,10,0,6,11,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524bae51cc4cf34618830c2),(4,p 0x6cc524baa49cc44f34518828c2),(4,p 0x5cb524aa641cc3cb24418820c2),(2,p 0x294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step4539 : Forces 16 158 11 [1,3,0,0,0,9,0,0,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step9898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9899⟩, step9900⟩, step9901⟩, True.intro⟩, step9902⟩, step9903⟩, True.intro⟩, step9904⟩, True.intro⟩, step9905⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4540 : Forces 16 158 11 [1,3,0,0,0,9,0,0,0,10,6,0,8,5,2] [] Required := by
  refine priced 10003 [(117,p 0x3e7b163d8a36cae59cc4d134618830c2),(351,p 0x3e7b163d8a32bae51cc4cf34618830c2),(117,p 0x3e7b163d8a32bae51cc44f34618830c2),(117,p 0x3e7b163d8a32bae51cc44f2c518828c2),(117,p 0x318c2a8a239cc2c91c318818c2),(526,p 0xc6309a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step4541 : Forces 16 158 11 [1,3,0,0,0,9,0,0,0,0,6,10,8,5,2] [] Required := by
  refine priced 118 [(4,p 0xfb2bae51cc4cf34618830c2),(4,p 0xdb2baa49cc44f34518828c2),(4,p 0xbaeaa641cc3cb24418820c2),(2,p 0x2a9a239ce2c91c318818c2)] ?_
  decide +kernel

end Pure16L158
