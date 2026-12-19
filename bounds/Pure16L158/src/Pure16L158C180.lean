import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step1759 : Forces 16 158 10 [1,3,0,0,0,0,0,8,0,0,0,0,6,5,2] [9] Required := by
  refine priced 118 [(4,p 0xfbefb25a505d54cf34618830c2),(4,p 0xfbedb25a5055344f34518828c2),(4,p 0xfb2bae52504d13cb24418820c2),(2,p 0x32baa4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step1760 : Forces 16 158 10 [1,3,9,0,0,0,0,8,0,0,0,0,6,5,2] [] Required := by
  refine collision 0 3 12 15 13 ?_
  decide +kernel

theorem step1761 : Forces 16 158 10 [1,3,0,9,0,0,0,8,0,0,0,0,6,5,2] [] Required := by
  refine priced 9999 [(370,p 0x7df7d92d282eaa2414834618830c2),(371,p 0x7df6572d282a9a231482c518828c2),(370,p 0x7d95d729282689a314824418820c2)] ?_
  decide +kernel

theorem step1762 : Forces 16 158 10 [1,3,0,0,9,0,0,8,0,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(278,p 0x7df7d92d282aa92629134618830c2),(555,p 0x7df6d72d282a990628d2c518828c2),(278,p 0x6d75d525282278c628b1c318818c2),(278,p 0x65755525282268c628b1c318818c2)] ?_
  decide +kernel

theorem step4632 : Forces 16 158 11 [1,3,0,0,0,9,0,8,0,0,0,0,6,5,2] [10] Required := by
  refine priced 118 [(4,p 0x7df7d92d282e51cc4cf34618830c2),(4,p 0x7df6d92d282a49cc44f34518828c2),(4,p 0x7d95d729282641cc3cb24418820c2),(2,p 0x6575494a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step4633 : Forces 16 158 11 [1,3,10,0,0,9,0,8,0,0,0,0,6,5,2] [] Required := by
  refine collision 1 3 12 15 13 ?_
  decide +kernel

theorem step4634 : Forces 16 158 11 [1,3,0,10,0,9,0,8,0,0,0,0,6,5,2] [] Required := by
  refine priced 10003 [(128,p 0x3efbec96941728e626414834618830c2),(257,p 0x3efbec96941528e622414834618830c2),(128,p 0x3efb6b96941524e622394834618830c2),(256,p 0x3eeaeb94941320e61e314824418820c2),(385,p 0x3ecaeb94941320e61a314824418820c2),(384,p 0x175494a439ce),(129,p 0xbaa4a52)] ?_
  decide +kernel

theorem step4635 : Forces 16 158 11 [1,3,0,0,10,9,0,8,0,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(417,p 0x3efbec96941528e612728f34618830c2),(416,p 0x3efb2b96941524e610728d2c518828c2),(417,p 0x1b5d75494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step4636 : Forces 16 158 11 [1,3,0,0,0,9,10,8,0,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6575494a459218c6)] ?_
  decide +kernel

theorem step4637 : Forces 16 158 11 [1,3,0,0,0,9,0,8,10,0,0,0,6,5,2] [] Required := by
  refine priced 10001 [(1333,p 0x3edae5a9229482641cc3cd24418820c2),(223,p 0x3ecae529229482239cc34b1c318818c2),(444,p 0x1b5d729492239cc3491c318818c2),(1111,p 0x17294a162108),(667,p 0xb5ac294a)] ?_
  decide +kernel

theorem step16083 : Forces 16 158 13 [1,3,0,0,0,9,0,8,0,10,0,0,6,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9eb5192d282e51cc4cf34618830c2),(4,p 0x3ef9ab5192d282a49cc44f34518828c2),(4,p 0x3ec96b51729282641cc3cb24418820c2),(2,p 0xc96b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step16084 : Forces 16 158 13 [1,3,12,0,0,9,0,8,0,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x64b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step16085 : Forces 16 158 13 [1,3,0,12,0,9,0,8,0,10,0,0,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x1f7cf5a8c96941528e622414834618830c2),(2,p 0x1f6cb5a8b94941320e61e314824418820c2),(1,p 0x5ad625290e738529418c6),(1,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step16086 : Forces 16 158 13 [1,3,0,0,12,9,0,8,0,10,0,0,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x1f7cf5a8c96941528e612728f34618830c2),(666,p 0xdae5ad45494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step16087 : Forces 16 158 13 [1,3,0,0,0,9,12,8,0,10,0,0,6,5,2] [] Required := by
  refine priced 10003 [(328,p 0x1f7cf5a8c96940b49c524c4d134618830c2),(164,p 0x1f7cf5a8b96940a49c524c44f34518828c2),(492,p 0xfb65ad45ca4a04a4e3cd24418820c2),(327,p 0x6d72d6a2a4a503491c318818c2),(164,p 0x64b5ac4a522c91c318818c2),(164,p 0xb5ac2108)] ?_
  decide +kernel

theorem step16088 : Forces 16 158 13 [1,3,0,0,0,9,0,8,12,10,0,0,6,5,2] [] Required := by
  refine priced 10000 [(115,p 0x1f7cf5a86ad231682e51cc4d134618830c2),(690,p 0xfb65ad42d692641cc3cd24418820c2),(229,p 0xfb65ad42d692641cc34d24418820c2),(345,p 0x7d72d6a2239cc34b1c318818c2),(690,p 0x6d72d6a2239cc3491c318818c2),(1494,p 0x2d6b162108)] ?_
  decide +kernel

theorem step21458 : Forces 16 158 15 [1,3,0,0,0,9,0,8,0,10,12,0,6,5,2] [14] Required := by
  refine priced 118 [(4,p 0x1f3d8b1ec5192d282e51cc4cf34618830c2),(4,p 0x1f3d8b1ac5192d282a49cc44f34518828c2),(4,p 0xf98c59729282641cc3cb24418820c2),(2,p 0x18c6094a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step21459 : Forces 16 158 15 [1,3,14,0,0,9,0,8,0,10,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xc6304a521ce7162108)] ?_
  decide +kernel

theorem step23282 : Forces 16 158 16 [1,3,0,14,0,9,0,8,0,10,12,0,6,5,2] [15] Required := by
  refine priced 118 [(4,p 0xf9ec58f628c96941728e626394834618830c2),(4,p 0xf9ec58d628c96941524e622394834518828c2),(4,p 0x7cc62cb94941320e61e294824418820c2),(2,p 0x318c12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step23283 : Forces 16 158 16 [1,3,15,14,0,9,0,8,0,10,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c12948739c294a)] ?_
  decide +kernel

theorem step23284 : Forces 16 158 16 [1,3,0,14,15,9,0,8,0,10,12,0,6,5,2] [] Required := by
  refine priced 9997 [(833,p 0x7cf62c7b145cb4a0a92730839439c834518828c2),(1667,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step25173 : Forces 16 158 17 [1,3,0,14,0,9,15,8,0,10,12,0,6,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1464b4a05a4e292626394834618830c2),(4,p 0x7cf62c6b1464b4a0524e252622394834518828c2),(4,p 0x1f318b2e525025271e294824418820c2),(2,p 0x18c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step25174 : Forces 16 158 17 [1,3,16,14,0,9,15,8,0,10,12,0,6,5,2] [] Required := by
  refine priced 10005 [(455,p 0x3e7b163d8a2e5a5029271293111ca40c51852882942),(909,p 0xf98c59529281a2948),(2272,p 0x94a4294a)] ?_
  decide +kernel

theorem step25175 : Forces 16 158 17 [1,3,0,14,16,9,15,8,0,10,12,0,6,5,2] [] Required := by
  refine priced 9997 [(833,p 0xf9ec58f628b96940a49c4a4c34518828c2),(1667,p 0x94a418c6)] ?_
  decide +kernel

theorem step25176 : Forces 16 158 17 [1,3,0,14,0,9,15,8,16,10,12,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step25177 : Forces 16 158 17 [1,3,0,14,0,9,15,8,0,10,12,16,6,5,2] [] Required := by
  refine collision 9 11 11 13 22 ?_
  decide +kernel

theorem step23285 : Forces 16 158 16 [1,3,0,14,0,9,15,8,0,10,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step25173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25174⟩, True.intro⟩, step25175⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25176⟩, True.intro⟩, True.intro⟩, step25177⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25178 : Forces 16 158 17 [1,3,0,14,0,9,0,8,15,10,12,0,6,5,2] [16] Required := by
  refine priced 118 [(4,p 0x3e7b163d8a18c49728e626394834618830c2),(4,p 0x3e7b16358a18c49524e622394834518828c2),(4,p 0xf98c59320e61e294824418820c2),(2,p 0x18c60739c294a1c318818c2)] ?_
  decide +kernel

theorem step25179 : Forces 16 158 17 [1,3,16,14,0,9,0,8,15,10,12,0,6,5,2] [] Required := by
  refine collision 1 4 7 10 33 ?_
  decide +kernel

theorem step25180 : Forces 16 158 17 [1,3,0,14,16,9,0,8,15,10,12,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step25181 : Forces 16 158 17 [1,3,0,14,0,9,16,8,15,10,12,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step25182 : Forces 16 158 17 [1,3,0,14,0,9,0,8,15,10,12,16,6,5,2] [] Required := by
  refine collision 9 11 11 13 22 ?_
  decide +kernel

theorem step23286 : Forces 16 158 16 [1,3,0,14,0,9,0,8,15,10,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step25178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25179⟩, True.intro⟩, step25180⟩, True.intro⟩, step25181⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25182⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23287 : Forces 16 158 16 [1,3,0,14,0,9,0,8,0,10,12,15,6,5,2] [] Required := by
  refine priced 118 [(4,p 0xc96941728e626394834618830c2),(4,p 0xc96941524e622394834518828c2),(4,p 0xb94941320e61e294824418820c2),(2,p 0x12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step21460 : Forces 16 158 15 [1,3,0,14,0,9,0,8,0,10,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step23282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23283⟩, True.intro⟩, step23284⟩, True.intro⟩, step23285⟩, True.intro⟩, step23286⟩, True.intro⟩, True.intro⟩, step23287⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23288 : Forces 16 158 16 [1,3,0,0,14,9,0,8,0,10,12,0,6,5,2] [15] Required := by
  refine priced 118 [(4,p 0xf9ec58f628c96941728e612728f34618830c2),(4,p 0xf9ec58d628c96941524e610728f34518828c2),(4,p 0x7cc62cb94941320e60e728b24418820c2),(2,p 0x631825290e73891c318818c2)] ?_
  decide +kernel

theorem step23289 : Forces 16 158 16 [1,3,15,0,14,9,0,8,0,10,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c12948739c2108)] ?_
  decide +kernel

theorem step23290 : Forces 16 158 16 [1,3,0,15,14,9,0,8,0,10,12,0,6,5,2] [] Required := by
  refine priced 9997 [(833,p 0x7cf62c7b145cb4a0a92730839439c834518828c2),(1667,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step23291 : Forces 16 158 16 [1,3,0,0,14,9,15,8,0,10,12,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step23292 : Forces 16 158 16 [1,3,0,0,14,9,0,8,15,10,12,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step23293 : Forces 16 158 16 [1,3,0,0,14,9,0,8,0,10,12,15,6,5,2] [] Required := by
  refine priced 118 [(4,p 0xc96941728e612728f34618830c2),(4,p 0xc96941524e610728f34518828c2),(4,p 0xb94941320e60e728b24418820c2),(2,p 0x25290e73891c318818c2)] ?_
  decide +kernel

theorem step21461 : Forces 16 158 15 [1,3,0,0,14,9,0,8,0,10,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step23288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23289⟩, step23290⟩, True.intro⟩, True.intro⟩, step23291⟩, True.intro⟩, step23292⟩, True.intro⟩, True.intro⟩, step23293⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21462 : Forces 16 158 15 [1,3,0,0,0,9,14,8,0,10,12,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step21463 : Forces 16 158 15 [1,3,0,0,0,9,0,8,14,10,12,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step21464 : Forces 16 158 15 [1,3,0,0,0,9,0,8,0,10,12,14,6,5,2] [] Required := by
  refine priced 118 [(4,p 0x192d282e51cc4cf34618830c2),(4,p 0x192d282a49cc44f34518828c2),(4,p 0x1729282641cc3cb24418820c2),(2,p 0x94a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step19581 : Forces 16 158 14 [1,3,0,0,0,9,0,8,0,10,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step21458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21459⟩, step21460⟩, step21461⟩, True.intro⟩, step21462⟩, True.intro⟩, step21463⟩, True.intro⟩, True.intro⟩, step21464⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16089 : Forces 16 158 13 [1,3,0,0,0,9,0,8,0,10,12,0,6,5,2] [] Required := by
  refine advance 12 15 ?_ step19581
  decide +kernel

theorem step16090 : Forces 16 158 13 [1,3,0,0,0,9,0,8,0,10,0,12,6,5,2] [] Required := by
  refine priced 10000 [(173,p 0xf9eb51b2d282e51cc44f34618830c2),(58,p 0xf9cb5192d282a49cc44f34518828c2),(174,p 0xf9ab5192d282a49cc44f34518828c2),(173,p 0xf9ab5172d282a49cc44f2c518828c2),(405,p 0xd96b51729282641cc3cd24418820c2),(404,p 0xb96b51525282239cc34b1c318818c2),(87,p 0x16b5894a439ce2c91c318818c2),(144,p 0x2d6b12948739c59218c6)] ?_
  decide +kernel

theorem step9966 : Forces 16 158 12 [1,3,0,0,0,9,0,8,0,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step16083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16084⟩, step16085⟩, step16086⟩, True.intro⟩, step16087⟩, True.intro⟩, step16088⟩, True.intro⟩, step16089⟩, step16090⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4638 : Forces 16 158 11 [1,3,0,0,0,9,0,8,0,10,0,0,6,5,2] [] Required := by
  refine advance 12 14 ?_ step9966
  decide +kernel

theorem step4639 : Forces 16 158 11 [1,3,0,0,0,9,0,8,0,0,10,0,6,5,2] [] Required := by
  refine priced 20 [(1,p 0x3e7b166d72d282649cc44d2c518828c2),(1,p 0x3e7b166d72d282649cc44d2c418820c2),(4,p 0xa92948739c59218c6)] ?_
  decide +kernel

theorem step4640 : Forces 16 158 11 [1,3,0,0,0,9,0,8,0,0,0,10,6,5,2] [] Required := by
  refine priced 10001 [(407,p 0x1f7d72d282a49cc44f34518828c2),(155,p 0x1f6d72d282a49cc44f34518828c2),(56,p 0x1f5d72d282649cc3cd2c418820c2),(84,p 0x1f5d729282641cc3cd24418820c2),(113,p 0x195d729282641cc3cb24418820c2),(84,p 0x195d725282641cc3cb24418820c2),(168,p 0x175d525282239cc3cb24318818c2),(29,p 0x175d525281e39cc34b24318818c2),(168,p 0x175d525281e39cc34b1c318818c2),(225,p 0x2eaaa4a503c739859218c6),(140,p 0xbaaa92940739c59218c6),(56,p 0xbaa992940739c59218c6),(590,p 0x2ea92948739c59218c6)] ?_
  decide +kernel

theorem step1763 : Forces 16 158 10 [1,3,0,0,0,9,0,8,0,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step4632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4633⟩, step4634⟩, step4635⟩, True.intro⟩, step4636⟩, True.intro⟩, step4637⟩, step4638⟩, step4639⟩, step4640⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1764 : Forces 16 158 10 [1,3,0,0,0,0,9,8,0,0,0,0,6,5,2] [] Required := by
  refine priced 10001 [(691,p 0x7df6d72d2814939344f2c518828c2),(50,p 0x7df5d7292812939344d24418820c2),(148,p 0x7db5d729281293913cb24418820c2),(173,p 0x7d95d729281293913cb24418820c2),(24,p 0x7d95d525281293913cb24318818c2),(124,p 0x7d95d525281293913cb1c318818c2),(25,p 0x7d75d525281293913cb1c318818c2),(98,p 0xcaea92948f2c91c318818c2),(716,p 0x5d525291a59218c6)] ?_
  decide +kernel

theorem step1765 : Forces 16 158 10 [1,3,0,0,0,0,0,8,9,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x195ca52879a59218c6)] ?_
  decide +kernel

theorem step4641 : Forces 16 158 11 [1,3,0,0,0,0,0,8,0,9,0,0,6,5,2] [10] Required := by
  refine priced 118 [(4,p 0x7df3d6a325a505d54cf34618830c2),(4,p 0x7df356a325a5055344f34518828c2),(4,p 0x7d92d6a2e52504d13cb24418820c2),(2,p 0x64b5ac4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step4642 : Forces 16 158 11 [1,3,10,0,0,0,0,8,0,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 12 15 13 ?_
  decide +kernel

theorem step4643 : Forces 16 158 11 [1,3,0,10,0,0,0,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 10002 [(333,p 0x3ef9ab5172d282a9a239482c518828c2),(334,p 0x3ef9ab5172d282a99e31482c518828c2),(666,p 0x3ec96b51529282289a314824418820c2),(1334,p 0x16b5894a479a294a)] ?_
  decide +kernel

theorem step4644 : Forces 16 158 11 [1,3,0,0,10,0,0,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 10002 [(81,p 0x3ef9eb5192d282a990628f34618830c2),(163,p 0x3ef9eb5192d282a990628f34518828c2),(81,p 0x3ef9ab5172d282a990628f34518828c2),(407,p 0x3ef9ab5172d282a990628f2c518828c2),(731,p 0x36b96b51525282278c628b1c318818c2),(244,p 0x36b96b51525282268c628b1c318818c2),(244,p 0x1294863182108)] ?_
  decide +kernel

theorem step16091 : Forces 16 158 13 [1,3,0,0,0,10,0,8,0,9,0,0,6,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9eb5192d282e51cc4cf34618830c2),(4,p 0x3ef9ab5192d282a49cc44f34518828c2),(4,p 0x3ec96b51729282641cc3cb24418820c2),(2,p 0xc96b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step16092 : Forces 16 158 13 [1,3,12,0,0,10,0,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x64b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step21465 : Forces 16 158 15 [1,3,0,12,0,10,0,8,0,9,0,0,6,5,2] [14] Required := by
  refine priced 118 [(4,p 0x1f7cf5a8c96941728e626394834618830c2),(4,p 0x1f7cd5a8c96941524e622394834518828c2),(4,p 0x1f64b5a8b94941320e61e294824418820c2),(2,p 0x192d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step21466 : Forces 16 158 15 [1,3,14,12,0,10,0,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x192d6b12948739c294a)] ?_
  decide +kernel

theorem step21467 : Forces 16 158 15 [1,3,0,12,14,10,0,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 10004 [(556,p 0xfbe7ad464b4a0a94730839441c834618830c2),(277,p 0x7d92d6a2e52504c839839ca24418820c2),(278,p 0x3ec96b51729282241cc24418820c2),(556,p 0x16b5894a439ce)] ?_
  decide +kernel

theorem step21468 : Forces 16 158 15 [1,3,0,12,0,10,14,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 10002 [(476,p 0xfbe6ad45cb4a0524e25262239482c518828c2),(476,p 0x7db2d6a2e525025271e314824418820c2),(477,p 0x3ec96b51529281a314824418820c2),(952,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step21469 : Forces 16 158 15 [1,3,0,12,0,10,0,8,14,9,0,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x7db2d6a16b49320e61a314824418820c2),(1666,p 0x16b58739c294a)] ?_
  decide +kernel

theorem step23294 : Forces 16 158 16 [1,3,0,12,0,10,0,8,0,9,14,0,6,5,2] [15] Required := by
  refine priced 118 [(4,p 0xf9ec58f628c96941728e626394834618830c2),(4,p 0xf9ec58d628c96941524e622394834518828c2),(4,p 0x7cc62cb94941320e61e294824418820c2),(2,p 0x318c12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step23295 : Forces 16 158 16 [1,3,15,12,0,10,0,8,0,9,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c12948739c294a)] ?_
  decide +kernel

theorem step23296 : Forces 16 158 16 [1,3,0,12,15,10,0,8,0,9,14,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x7cf62c7b1464b4a0a94730839441c834618830c2),(1,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step23297 : Forces 16 158 16 [1,3,0,12,0,10,15,8,0,9,14,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step23298 : Forces 16 158 16 [1,3,0,12,0,10,0,8,15,9,14,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step23299 : Forces 16 158 16 [1,3,0,12,0,10,0,8,0,9,14,15,6,5,2] [] Required := by
  refine priced 118 [(4,p 0xc96941728e626394834618830c2),(4,p 0xc96941524e622394834518828c2),(4,p 0xb94941320e61e294824418820c2),(2,p 0x12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step21470 : Forces 16 158 15 [1,3,0,12,0,10,0,8,0,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step23294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23295⟩, True.intro⟩, step23296⟩, True.intro⟩, step23297⟩, True.intro⟩, step23298⟩, True.intro⟩, True.intro⟩, step23299⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21471 : Forces 16 158 15 [1,3,0,12,0,10,0,8,0,9,0,14,6,5,2] [] Required := by
  refine priced 10000 [(173,p 0x7cf5a8d96941728e622394834618830c2),(58,p 0x7ce5a8c96941524e622394834518828c2),(174,p 0x7cd5a8c96941524e622394834518828c2),(173,p 0x7cd5a8b96941524e62239482c518828c2),(405,p 0x6cb5a8b94941320e61e314824418820c2),(404,p 0x5cb5a8a9294111ce61a29481c318818c2),(87,p 0x2d6b12948739c294a1c318818c2),(144,p 0x5ad625290e738529418c6)] ?_
  decide +kernel

theorem step19582 : Forces 16 158 14 [1,3,0,12,0,10,0,8,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step21465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21466⟩, True.intro⟩, step21467⟩, True.intro⟩, step21468⟩, True.intro⟩, step21469⟩, True.intro⟩, step21470⟩, step21471⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16093 : Forces 16 158 13 [1,3,0,12,0,10,0,8,0,9,0,0,6,5,2] [] Required := by
  refine advance 12 15 ?_ step19582
  decide +kernel

theorem step21472 : Forces 16 158 15 [1,3,0,0,12,10,0,8,0,9,0,0,6,5,2] [14] Required := by
  refine priced 118 [(4,p 0x1f7cf5a8c96941728e612728f34618830c2),(4,p 0x1f7cd5a8c96941524e610728f34518828c2),(4,p 0x1f64b5a8b94941320e60e728b24418820c2),(2,p 0x325ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step21473 : Forces 16 158 15 [1,3,14,0,12,10,0,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 9999 [(566,p 0xfbe7ad464b4a0a94730839478c41862083102),(377,p 0x7d92d6a2a525044839858841842082102),(755,p 0x6572d6a2a4a504473982108)] ?_
  decide +kernel

theorem step21474 : Forces 16 158 15 [1,3,0,14,12,10,0,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 10003 [(444,p 0xfbe7ad464b4a0a94730939441c834618830c2),(223,p 0xfbe7ad464b4a0a92730839439c834618830c2),(666,p 0x36b96b51525282239cc1c318818c2)] ?_
  decide +kernel

theorem step21475 : Forces 16 158 15 [1,3,0,0,12,10,14,8,0,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step21476 : Forces 16 158 15 [1,3,0,0,12,10,0,8,14,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step21477 : Forces 16 158 15 [1,3,0,0,12,10,0,8,0,9,14,0,6,5,2] [] Required := by
  refine priced 9999 [(208,p 0xf9ec58f628d96941728e612729134618830c2),(417,p 0xf9ec58f628c96941528e610728f34618830c2),(833,p 0x6b185494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step21478 : Forces 16 158 15 [1,3,0,0,12,10,0,8,0,9,0,14,6,5,2] [] Required := by
  refine priced 10000 [(173,p 0x7cf5a8d96941728e610728f34618830c2),(58,p 0x7ce5a8c96941524e610728f34518828c2),(174,p 0x7cd5a8c96941524e610728f34518828c2),(173,p 0x7cd5a8b96941524e610728f2c518828c2),(405,p 0x6cb5a8b94941320e60e728d24418820c2),(404,p 0x2e5ad45494a088e730b1c318818c2),(87,p 0x5ad625290e73891c318818c2),(144,p 0xb5ac4a521ce71218c6)] ?_
  decide +kernel

theorem step19583 : Forces 16 158 14 [1,3,0,0,12,10,0,8,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step21472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21473⟩, step21474⟩, True.intro⟩, True.intro⟩, step21475⟩, True.intro⟩, step21476⟩, True.intro⟩, step21477⟩, step21478⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16094 : Forces 16 158 13 [1,3,0,0,12,10,0,8,0,9,0,0,6,5,2] [] Required := by
  refine advance 12 15 ?_ step19583
  decide +kernel

theorem step16095 : Forces 16 158 13 [1,3,0,0,0,10,12,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 9999 [(714,p 0x1f7cd5a8b96940a49c4a4c44f2c518828c2),(357,p 0xfb65ad45ca4a04a4e3cd24418820c2),(358,p 0x6d72d6a2a4a503491c318818c2),(357,p 0x16b5894a459218c6)] ?_
  decide +kernel

theorem step16096 : Forces 16 158 13 [1,3,0,0,0,10,0,8,12,9,0,0,6,5,2] [] Required := by
  refine priced 10000 [(115,p 0x1f7cf5a86ad231682e51cc4d134618830c2),(690,p 0xfb65ad42d692641cc3cd24418820c2),(229,p 0xfb65ad42d692641cc34d24418820c2),(345,p 0x7d72d6a2239cc34b1c318818c2),(690,p 0x6d72d6a2239cc3491c318818c2),(1494,p 0x2d6b162108)] ?_
  decide +kernel

theorem step16097 : Forces 16 158 13 [1,3,0,0,0,10,0,8,0,9,12,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x1f3d8b1ac5172d282a49cc44d2c518828c2),(1,p 0x12948739c59218c6)] ?_
  decide +kernel

theorem step16098 : Forces 16 158 13 [1,3,0,0,0,10,0,8,0,9,0,12,6,5,2] [] Required := by
  refine priced 10000 [(173,p 0xf9eb51b2d282e51cc44f34618830c2),(58,p 0xf9cb5192d282a49cc44f34518828c2),(174,p 0xf9ab5192d282a49cc44f34518828c2),(173,p 0xf9ab5172d282a49cc44f2c518828c2),(405,p 0xd96b51729282641cc3cd24418820c2),(404,p 0xb96b51525282239cc34b1c318818c2),(87,p 0x16b5894a439ce2c91c318818c2),(144,p 0x2d6b12948739c59218c6)] ?_
  decide +kernel

theorem step9967 : Forces 16 158 12 [1,3,0,0,0,10,0,8,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step16091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16092⟩, step16093⟩, step16094⟩, True.intro⟩, step16095⟩, True.intro⟩, step16096⟩, True.intro⟩, step16097⟩, step16098⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4645 : Forces 16 158 11 [1,3,0,0,0,10,0,8,0,9,0,0,6,5,2] [] Required := by
  refine advance 12 14 ?_ step9967
  decide +kernel

theorem step4646 : Forces 16 158 11 [1,3,0,0,0,0,10,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 10000 [(741,p 0x3ef9ab5172d2814939344f2c518828c2),(370,p 0x3ec96b51729281293913cb24418820c2),(370,p 0x1b5cb5a8a92940f34b1c318818c2)] ?_
  decide +kernel

theorem step4647 : Forces 16 158 11 [1,3,0,0,0,0,0,8,10,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x64b5ac79a59218c6)] ?_
  decide +kernel

theorem step4648 : Forces 16 158 11 [1,3,0,0,0,0,0,8,0,9,10,0,6,5,2] [] Required := by
  refine priced 9998 [(769,p 0x3e7b163d8a2e5a505d344f2c518828c2),(769,p 0xc6304a523cd2c91c318818c2),(770,p 0x94a479a59218c6),(769,p 0x94a46962108)] ?_
  decide +kernel

theorem step4649 : Forces 16 158 11 [1,3,0,0,0,0,0,8,0,9,0,10,6,5,2] [] Required := by
  refine priced 10003 [(26,p 0x1f3d6a3e72505d54cf34618830c2),(25,p 0x1f3d6a36625055544f34618830c2),(52,p 0x1f3d6a36625055344f34518828c2),(25,p 0x1f3d6a325a5055344f34518828c2),(308,p 0x1f3d6a2e5a5055344f34518828c2),(77,p 0x1f3d6a2e5a5055344d2c518828c2),(461,p 0x192d6a2a525045134b24318818c2),(1000,p 0x172d6a2a4a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step1766 : Forces 16 158 10 [1,3,0,0,0,0,0,8,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step4641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4642⟩, step4643⟩, step4644⟩, step4645⟩, step4646⟩, True.intro⟩, step4647⟩, True.intro⟩, step4648⟩, step4649⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1767 : Forces 16 158 10 [1,3,0,0,0,0,0,8,0,0,9,0,6,5,2] [] Required := by
  refine priced 20 [(1,p 0x7cf62ceae5a5055344d2c518828c2),(1,p 0x7cf62ccae5a5055344d2c518828c2),(2,p 0x5494a479a59218c6)] ?_
  decide +kernel

theorem step1768 : Forces 16 158 10 [1,3,0,0,0,0,0,8,0,0,0,9,6,5,2] [] Required := by
  refine priced 10001 [(407,p 0x3efae5a5055344f34518828c2),(155,p 0x3edae5a5055344f34518828c2),(56,p 0x3ebae5a504d33cd2c418820c2),(84,p 0x3ebae52504d13cd24418820c2),(113,p 0x32bae52504d13cb24418820c2),(84,p 0x32bae4a504d13cb24418820c2),(168,p 0x2ebaa4a5044f3cb24318818c2),(29,p 0x2ebaa4a503cf34b24318818c2),(168,p 0x2ebaa4a503cf34b1c318818c2),(225,p 0x5d55494a079e59218c6),(140,p 0x5d55494a079a59218c6),(56,p 0x5d54c94a079a59218c6),(590,p 0x175494a479a59218c6)] ?_
  decide +kernel

theorem step828 : Forces 16 158 9 [1,3,0,0,0,0,0,8,0,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step1759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step1760⟩, step1761⟩, step1762⟩, step1763⟩, step1764⟩, True.intro⟩, step1765⟩, step1766⟩, step1767⟩, step1768⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1769 : Forces 16 158 10 [1,3,0,0,0,0,0,0,8,0,0,0,6,5,2] [9] Required := by
  refine priced 118 [(4,p 0xfbef98a4975d54cf34618830c2),(4,p 0xfbed98a49755344f34518828c2),(4,p 0xfb2b96a4954d13cb24418820c2),(2,p 0x32b94a5113cd2c91c318818c2)] ?_
  decide +kernel

theorem step1770 : Forces 16 158 10 [1,3,9,0,0,0,0,0,8,0,0,0,6,5,2] [] Required := by
  refine collision 0 3 12 15 13 ?_
  decide +kernel

theorem step1771 : Forces 16 158 10 [1,3,0,9,0,0,0,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 10002 [(294,p 0x7df6cc524baa99e39482c518828c2),(294,p 0x7df5cb524aa689e31482c418820c2),(883,p 0x7d95cb524aa679e314824418820c2),(1176,p 0x17294a2279a294a)] ?_
  decide +kernel

theorem step4650 : Forces 16 158 11 [1,3,0,0,9,0,0,0,8,0,0,0,6,5,2] [10] Required := by
  refine priced 118 [(4,p 0x7df7cc524baea92628f34618830c2),(4,p 0x7df6cc524baa990628f34518828c2),(4,p 0x7d95cb524aa688e628b24418820c2),(2,p 0x657294a2278c63091c318818c2)] ?_
  decide +kernel

theorem step4651 : Forces 16 158 11 [1,3,10,0,9,0,0,0,8,0,0,0,6,5,2] [] Required := by
  refine collision 1 3 12 15 13 ?_
  decide +kernel

theorem step4652 : Forces 16 158 11 [1,3,0,10,9,0,0,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 10001 [(741,p 0x3efb662925d54c8314398834518828c2),(370,p 0x3ecae5a9255344731431882c418820c2),(370,p 0x5ca52889e318c),(186,p 0x5294)] ?_
  decide +kernel

theorem step16099 : Forces 16 158 13 [1,3,0,0,9,10,0,0,8,0,0,0,6,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe62925d728e612728f34618830c2),(4,p 0x3efb662925d524e610728f34518828c2),(4,p 0x3ecae5a9255320e60e728b24418820c2),(2,p 0x195ca52888e73891c318818c2)] ?_
  decide +kernel

theorem step16100 : Forces 16 158 13 [1,3,12,0,9,10,0,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xcae529444739c2108)] ?_
  decide +kernel

theorem step16101 : Forces 16 158 13 [1,3,0,12,9,10,0,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 10002 [(370,p 0x1f7df35492ea94730939441c834618830c2),(371,p 0x1f7db31492ea92730939439c834618830c2),(370,p 0x6d754a52499e39cc1c318818c2),(370,p 0x17294a2239ce)] ?_
  decide +kernel

theorem step16102 : Forces 16 158 13 [1,3,0,0,9,10,12,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 10001 [(323,p 0x1f7df35492e5a0e290612829134618830c2),(322,p 0x1f7db31492e520e250612828f34518828c2),(968,p 0x1b5d5294912840b1c318818c2),(645,p 0x5ad6)] ?_
  decide +kernel

theorem step16103 : Forces 16 158 13 [1,3,0,0,9,10,0,12,8,0,0,0,6,5,2] [] Required := by
  refine priced 10001 [(323,p 0x1f7df354916a41728e612729134618830c2),(322,p 0x1f7db314916a41524e612728f34518828c2),(968,p 0x6d754a52478e730b1c318818c2),(645,p 0x5ad6)] ?_
  decide +kernel

theorem step16104 : Forces 16 158 13 [1,3,0,0,9,10,0,0,8,12,0,0,6,5,2] [] Required := by
  refine priced 10006 [(556,p 0x1f7cf5a86ad25d528e612728f34618830c2),(1111,p 0x6d72d6a2678e730b1c318818c2),(555,p 0x44739c2108)] ?_
  decide +kernel

theorem step21479 : Forces 16 158 15 [1,3,0,0,9,10,0,0,8,0,12,0,6,5,2] [14] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925d728e612728f34618830c2),(4,p 0x1f3d8b3662925d524e610728f34518828c2),(4,p 0x1f318b2e5a9255320e60e728b24418820c2),(2,p 0x18c60a52888e73891c318818c2)] ?_
  decide +kernel

theorem step21480 : Forces 16 158 15 [1,3,14,0,9,10,0,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xc630529444739c2108)] ?_
  decide +kernel

theorem step21481 : Forces 16 158 15 [1,3,0,14,9,10,0,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 10002 [(455,p 0xf9ec59f31492ea92730839439c834618830c2),(454,p 0xf9ec5992d492e992730839439c834518828c2),(1364,p 0x294a2239ce)] ?_
  decide +kernel

theorem step23300 : Forces 16 158 16 [1,3,0,0,9,10,14,0,8,0,12,0,6,5,2] [15] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step23301 : Forces 16 158 16 [1,3,15,0,9,10,14,0,8,0,12,0,6,5,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step23302 : Forces 16 158 16 [1,3,0,15,9,10,14,0,8,0,12,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 24 ?_
  decide +kernel

theorem step25183 : Forces 16 158 17 [1,3,0,0,9,10,14,15,8,0,12,0,6,5,2] [16] Required := by
  refine priced 118 [(4,p 0x3e7b167cc5245a902d4714a30f34618830c2),(4,p 0x1f3d8b3662922d4814a38f34518828c2),(4,p 0xf98c5972d4914a40b24418820c2),(2,p 0x318c14a5091c318818c2)] ?_
  decide +kernel

theorem step25184 : Forces 16 158 17 [1,3,16,0,9,10,14,15,8,0,12,0,6,5,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step25185 : Forces 16 158 17 [1,3,0,16,9,10,14,15,8,0,12,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x7cf62cc96a48b520528e2c518828c2)] ?_
  decide +kernel

theorem step25186 : Forces 16 158 17 [1,3,0,0,9,10,14,15,8,16,12,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step25187 : Forces 16 158 17 [1,3,0,0,9,10,14,15,8,0,12,16,6,5,2] [] Required := by
  refine collision 6 8 11 15 29 ?_
  decide +kernel

theorem step23303 : Forces 16 158 16 [1,3,0,0,9,10,14,15,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step25183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25184⟩, step25185⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25186⟩, True.intro⟩, step25187⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23304 : Forces 16 158 16 [1,3,0,0,9,10,14,0,8,15,12,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x7cf62c7b1435892e520e250612828f34618830c2),(1,p 0x358c12840b1c318818c2),(1,p 0x21081218c6)] ?_
  decide +kernel

theorem step23305 : Forces 16 158 16 [1,3,0,0,9,10,14,0,8,0,12,15,6,5,2] [] Required := by
  refine collision 4 7 10 13 33 ?_
  decide +kernel

theorem step21482 : Forces 16 158 15 [1,3,0,0,9,10,14,0,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step23300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23301⟩, step23302⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23303⟩, True.intro⟩, step23304⟩, True.intro⟩, step23305⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23306 : Forces 16 158 16 [1,3,0,0,9,10,0,14,8,0,12,0,6,5,2] [15] Required := by
  refine priced 118 [(4,p 0xf9ec59f314916a41728e612728f34618830c2),(4,p 0xf9ec59b314916a41524e610728f34518828c2),(4,p 0xf98c5972d4914a41320e60e728b24418820c2),(2,p 0x6318294a0e73891c318818c2)] ?_
  decide +kernel

theorem step23307 : Forces 16 158 16 [1,3,15,0,9,10,0,14,8,0,12,0,6,5,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step23308 : Forces 16 158 16 [1,3,0,15,9,10,0,14,8,0,12,0,6,5,2] [] Required := by
  refine priced 12 [(1,p 0x7cf62ce98a48b520a92730939439c834618830c2)] ?_
  decide +kernel

theorem step25188 : Forces 16 158 17 [1,3,0,0,9,10,15,14,8,0,12,0,6,5,2] [16] Required := by
  refine priced 118 [(4,p 0x3e7b167cc5245a902d4714a30f34618830c2),(4,p 0x1f3d8b3662922d4814a38f34518828c2),(4,p 0xf98c5972d4914a40b24418820c2),(2,p 0x318c14a5091c318818c2)] ?_
  decide +kernel

theorem step25189 : Forces 16 158 17 [1,3,16,0,9,10,15,14,8,0,12,0,6,5,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step25190 : Forces 16 158 17 [1,3,0,16,9,10,15,14,8,0,12,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 25 ?_
  decide +kernel

theorem step25992 : Forces 16 158 18 [1,3,0,0,9,10,15,14,8,16,12,0,6,5,2] [17] Required := by
  refine priced 118 [(4,p 0x3e7b163d8a18c48f34618830c2),(4,p 0x3e7b16358a18c48f34518828c2),(4,p 0xf98c58b24418820c2),(2,p 0x18c6091c318818c2)] ?_
  decide +kernel

theorem step25993 : Forces 16 158 18 [1,3,17,0,9,10,15,14,8,16,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xc6302108)] ?_
  decide +kernel

theorem step25994 : Forces 16 158 18 [1,3,0,17,9,10,15,14,8,16,12,0,6,5,2] [] Required := by
  refine collision 3 6 8 11 36 ?_
  decide +kernel

theorem step25995 : Forces 16 158 18 [1,3,0,0,9,10,15,14,8,16,12,17,6,5,2] [] Required := by
  refine collision 9 11 11 14 28 ?_
  decide +kernel

theorem step25191 : Forces 16 158 17 [1,3,0,0,9,10,15,14,8,16,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step25992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25993⟩, step25994⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25995⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25192 : Forces 16 158 17 [1,3,0,0,9,10,15,14,8,0,12,16,6,5,2] [] Required := by
  refine collision 6 8 11 15 29 ?_
  decide +kernel

theorem step23309 : Forces 16 158 16 [1,3,0,0,9,10,15,14,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step25188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25189⟩, step25190⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25191⟩, True.intro⟩, step25192⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23310 : Forces 16 158 16 [1,3,0,0,9,10,0,14,8,15,12,0,6,5,2] [] Required := by
  refine priced 5002 [(345,p 0x3e7b163d8a1ac49528e612728f34618830c2),(172,p 0xc63078e73091c318818c2),(345,p 0x1ce71218c6)] ?_
  decide +kernel

theorem step23311 : Forces 16 158 16 [1,3,0,0,9,10,0,14,8,0,12,15,6,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f314916a41728e612728f34618830c2),(4,p 0x1b314916a41524e610728f34518828c2),(4,p 0x172d4914a41320e60e728b24418820c2),(2,p 0x294a0e73891c318818c2)] ?_
  decide +kernel

theorem step21483 : Forces 16 158 15 [1,3,0,0,9,10,0,14,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step23306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23307⟩, step23308⟩, True.intro⟩, True.intro⟩, step23309⟩, True.intro⟩, True.intro⟩, step23310⟩, True.intro⟩, step23311⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21484 : Forces 16 158 15 [1,3,0,0,9,10,0,0,8,14,12,0,6,5,2] [] Required := by
  refine priced 5002 [(345,p 0xf9ec58f6286b125d728e612728f34618830c2),(172,p 0xc63088e73891c318818c2),(345,p 0x111ce71218c6)] ?_
  decide +kernel

theorem step21485 : Forces 16 158 15 [1,3,0,0,9,10,0,0,8,0,12,14,6,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925d728e612728f34618830c2),(4,p 0x3662925d524e610728f34518828c2),(4,p 0x2e5a9255320e60e728b24418820c2),(2,p 0xa52888e73891c318818c2)] ?_
  decide +kernel

theorem step19584 : Forces 16 158 14 [1,3,0,0,9,10,0,0,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step21479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21480⟩, step21481⟩, True.intro⟩, True.intro⟩, step21482⟩, step21483⟩, True.intro⟩, step21484⟩, True.intro⟩, step21485⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16105 : Forces 16 158 13 [1,3,0,0,9,10,0,0,8,0,12,0,6,5,2] [] Required := by
  refine advance 12 15 ?_ step19584
  decide +kernel

theorem step16106 : Forces 16 158 13 [1,3,0,0,9,10,0,0,8,0,0,12,6,5,2] [] Required := by
  refine priced 10001 [(407,p 0xfbe5a925d524e610728f34518828c2),(155,p 0xfb65a925d524e610728f34518828c2),(56,p 0xfae5a925d324e60e728d2c418820c2),(84,p 0xfae5a9255320e60e728d24418820c2),(113,p 0xcae5a9255320e60e728b24418820c2),(84,p 0xcae5a924d320e60e728b24418820c2),(168,p 0xbae52924d11ce60e728b24318818c2),(29,p 0x5d729492678e730b24318818c2),(168,p 0x5d729492678e730b1c318818c2),(225,p 0xbaa52924cf1ce61218c6),(140,p 0x2ea94a4931ce71218c6),(56,p 0xb94a5131ce71218c6),(590,p 0xb94a5111ce71218c6)] ?_
  decide +kernel

theorem step9968 : Forces 16 158 12 [1,3,0,0,9,10,0,0,8,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step16099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16100⟩, step16101⟩, True.intro⟩, True.intro⟩, step16102⟩, step16103⟩, True.intro⟩, step16104⟩, step16105⟩, step16106⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4653 : Forces 16 158 11 [1,3,0,0,9,10,0,0,8,0,0,0,6,5,2] [] Required := by
  refine advance 12 14 ?_ step9968
  decide +kernel

end Pure16L158
