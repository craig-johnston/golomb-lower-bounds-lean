import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4914 : Forces 15 137 11 [1,3,0,9,0,6,8,0,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aebacae520e250622394834518828c2),(2,p 0x3aeaebaa4a0e21061e314824418820c2),(2,p 0x7575554c841c314a1c318818c2)] ?_
  decide +kernel

theorem step4915 : Forces 15 137 11 [1,3,10,9,0,6,8,0,0,0,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step4916 : Forces 15 137 11 [1,3,0,9,10,6,8,0,0,0,0,0,5,2] [] Required := by
  refine priced 10000 [(91,p 0xebaebab9483894184a0a34618830c2),(454,p 0xebaeb2b9483894184a0a34518828c2),(182,p 0xebaeb2a948389418420a2c518828c2),(182,p 0xebacaea928388418420a2c518828c2),(182,p 0x3acaeaa6420e1c318818c2),(182,p 0x3abaaaa6420e1c318818c2)] ?_
  decide +kernel

theorem step4917 : Forces 15 137 11 [1,3,0,9,0,6,8,10,0,0,0,0,5,2] [] Required := by
  refine priced 10005 [(455,p 0x1d75d64b4a0524e292622414834518828c2),(454,p 0xebabae525025271e314824418820c2),(455,p 0xebabaa525025271e314824418820c2)] ?_
  decide +kernel

theorem step10953 : Forces 15 137 12 [1,3,0,9,0,6,8,0,10,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e250622394834518828c2),(2,p 0x1d7572d492a4a0e21061e314824418820c2),(2,p 0x3abaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step10954 : Forces 15 137 12 [1,3,11,9,0,6,8,0,10,0,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step10955 : Forces 15 137 12 [1,3,0,9,11,6,8,0,10,0,0,0,5,2] [] Required := by
  refine priced 25 [(1,p 0xebae9ca49729071483094144a083c718838c2),(1,p 0x75d74c524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step10956 : Forces 15 137 12 [1,3,0,9,0,6,8,11,10,0,0,0,5,2] [] Required := by
  refine priced 10003 [(278,p 0xebae9ca48c5205a8e294626494834618830c2),(833,p 0x3aeae5a9229481e314824418820c2),(278,p 0x3acae529229481e314824418820c2),(278,p 0xc6305294)] ?_
  decide +kernel

theorem step20548 : Forces 15 137 13 [1,3,0,9,0,6,8,0,10,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step20549 : Forces 15 137 13 [1,3,12,9,0,6,8,0,10,11,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step20550 : Forces 15 137 13 [1,3,0,9,12,6,8,0,10,11,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step20551 : Forces 15 137 13 [1,3,0,9,0,6,8,12,10,11,0,0,5,2] [] Required := by
  refine priced 7 [(1,p 0xeba62d42d691e39482c418820c2)] ?_
  decide +kernel

theorem step20552 : Forces 15 137 13 [1,3,0,9,0,6,8,0,10,11,12,0,5,2] [] Required := by
  refine priced 10004 [(152,p 0x74e62c731439892e5a0e290626414834618830c2),(303,p 0x74e62c731439892e520e290622394834618830c2),(757,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step30411 : Forces 15 137 14 [1,3,0,9,0,6,8,0,10,11,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step30412 : Forces 15 137 14 [1,3,13,9,0,6,8,0,10,11,0,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step30413 : Forces 15 137 14 [1,3,0,9,13,6,8,0,10,11,0,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step30414 : Forces 15 137 14 [1,3,0,9,0,6,8,13,10,11,0,12,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step30415 : Forces 15 137 14 [1,3,0,9,0,6,8,0,10,11,13,12,5,2] [] Required := by
  refine priced 10002 [(294,p 0x2a520e25061e394834518828c2),(588,p 0x2a4a0e25061e394824418820c2),(589,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step20553 : Forces 15 137 13 [1,3,0,9,0,6,8,0,10,11,0,12,5,2] [] Required := by
  refine splitGap ?_ step30411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30412⟩, True.intro⟩, step30413⟩, True.intro⟩, True.intro⟩, step30414⟩, True.intro⟩, True.intro⟩, step30415⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10957 : Forces 15 137 12 [1,3,0,9,0,6,8,0,10,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step20548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20549⟩, True.intro⟩, step20550⟩, True.intro⟩, True.intro⟩, step20551⟩, True.intro⟩, True.intro⟩, step20552⟩, step20553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10958 : Forces 15 137 12 [1,3,0,9,0,6,8,0,10,0,11,0,5,2] [] Required := by
  refine priced 10003 [(192,p 0xe9cc59d39492e5a0e29062641483c618830c2),(193,p 0xe9cc59d39492e520e290622394834618830c2),(96,p 0xe9cc5992d492a4a0e25061e394824418820c2),(96,p 0xe9cc5992d492a4a0e21061e314824418820c2),(577,p 0xe9cc5972d492a4a0e21061e314824418820c2),(96,p 0xe9cc5972d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step10959 : Forces 15 137 12 [1,3,0,9,0,6,8,0,10,0,0,11,5,2] [] Required := by
  refine priced 10002 [(204,p 0x75d39492e520e29062641483c618830c2),(612,p 0x7592d492a4a0e25061e394824418820c2),(613,p 0x7572949264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step4918 : Forces 15 137 11 [1,3,0,9,0,6,8,0,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step10953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10954⟩, True.intro⟩, step10955⟩, True.intro⟩, True.intro⟩, step10956⟩, True.intro⟩, step10957⟩, step10958⟩, step10959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10960 : Forces 15 137 12 [1,3,0,9,0,6,8,0,0,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e250622394834518828c2),(2,p 0x1d74b5a8baa4a0e21061e314824418820c2),(2,p 0xe96b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step10961 : Forces 15 137 12 [1,3,11,9,0,6,8,0,0,10,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step10962 : Forces 15 137 12 [1,3,0,9,11,6,8,0,0,10,0,0,5,2] [] Required := by
  refine priced 68 [(1,p 0xeba72d4757290714830a4144a083c718838c2),(1,p 0xeba72d4657290714830941442083c618830c2),(4,p 0x75d396a32b948389418420a34518828c2)] ?_
  decide +kernel

theorem step10963 : Forces 15 137 12 [1,3,0,9,0,6,8,11,0,10,0,0,5,2] [] Required := by
  refine priced 10003 [(417,p 0xeba72d464b4a0524e292622414834618830c2),(583,p 0xeba62d45ca4a04a4e25261e314824418820c2),(83,p 0xeba62d454a4a04a4e25261e314824418820c2),(84,p 0x75d316a2a525025271e314824418820c2),(83,p 0x75b2d6a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step20554 : Forces 15 137 13 [1,3,0,9,0,6,8,0,11,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step20555 : Forces 15 137 13 [1,3,12,9,0,6,8,0,11,10,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step20556 : Forces 15 137 13 [1,3,0,9,12,6,8,0,11,10,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step20557 : Forces 15 137 13 [1,3,0,9,0,6,8,12,11,10,0,0,5,2] [] Required := by
  refine priced 7 [(1,p 0xeba62d42d691e39482c418820c2)] ?_
  decide +kernel

theorem step20558 : Forces 15 137 13 [1,3,0,9,0,6,8,0,11,10,12,0,5,2] [] Required := by
  refine priced 10004 [(152,p 0x74e62c731439892e5a0e290626414834618830c2),(303,p 0x74e62c731439892e520e290622394834618830c2),(757,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step30416 : Forces 15 137 14 [1,3,0,9,0,6,8,0,11,10,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step30417 : Forces 15 137 14 [1,3,13,9,0,6,8,0,11,10,0,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step30418 : Forces 15 137 14 [1,3,0,9,13,6,8,0,11,10,0,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step30419 : Forces 15 137 14 [1,3,0,9,0,6,8,13,11,10,0,12,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step30420 : Forces 15 137 14 [1,3,0,9,0,6,8,0,11,10,13,12,5,2] [] Required := by
  refine priced 10002 [(294,p 0x2a520e25061e394834518828c2),(588,p 0x2a4a0e25061e394824418820c2),(589,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step20559 : Forces 15 137 13 [1,3,0,9,0,6,8,0,11,10,0,12,5,2] [] Required := by
  refine splitGap ?_ step30416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30417⟩, True.intro⟩, step30418⟩, True.intro⟩, True.intro⟩, step30419⟩, True.intro⟩, True.intro⟩, step30420⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10964 : Forces 15 137 12 [1,3,0,9,0,6,8,0,11,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step20554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20555⟩, True.intro⟩, step20556⟩, True.intro⟩, True.intro⟩, step20557⟩, True.intro⟩, True.intro⟩, step20558⟩, step20559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10965 : Forces 15 137 12 [1,3,0,9,0,6,8,0,0,10,11,0,5,2] [] Required := by
  refine priced 10004 [(192,p 0xe9cc58e628eae5a0e29062241483c718838c2),(193,p 0xe9cc58e628eae5a0e29062241483c618830c2),(769,p 0xe9cc58c628baa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step20560 : Forces 15 137 13 [1,3,0,9,0,6,8,0,0,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250622394834518828c2),(2,p 0x74b5a8baa4a0e21061e314824418820c2),(2,p 0x16b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step20561 : Forces 15 137 13 [1,3,12,9,0,6,8,0,0,10,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step20562 : Forces 15 137 13 [1,3,0,9,12,6,8,0,0,10,0,11,5,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step20563 : Forces 15 137 13 [1,3,0,9,0,6,8,12,0,10,0,11,5,2] [] Required := by
  refine priced 10002 [(238,p 0x3a72d464b4a0524e292622414834618830c2),(714,p 0x3a62d45ca4a04a4e25261e394824418820c2),(477,p 0x1d2d6a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step30421 : Forces 15 137 14 [1,3,0,9,0,6,8,0,12,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step30422 : Forces 15 137 14 [1,3,13,9,0,6,8,0,12,10,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step30423 : Forces 15 137 14 [1,3,0,9,13,6,8,0,12,10,0,11,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step30424 : Forces 15 137 14 [1,3,0,9,0,6,8,13,12,10,0,11,5,2] [] Required := by
  refine priced 9996 [(208,p 0x74e5a86ad22d6826414834618830c2),(625,p 0x3a62d42d691e394824418820c2),(625,p 0x1d2d6a1e314824418820c2)] ?_
  decide +kernel

theorem step30425 : Forces 15 137 14 [1,3,0,9,0,6,8,0,12,10,13,11,5,2] [] Required := by
  refine priced 10004 [(323,p 0x2e5a0e29062641483c718838c2),(752,p 0x2a4a0e25061e314824418820c2),(215,p 0x8420314a1c318818c2)] ?_
  decide +kernel

theorem step20564 : Forces 15 137 13 [1,3,0,9,0,6,8,0,12,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step30421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30422⟩, True.intro⟩, step30423⟩, True.intro⟩, True.intro⟩, step30424⟩, True.intro⟩, True.intro⟩, step30425⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20565 : Forces 15 137 13 [1,3,0,9,0,6,8,0,0,10,12,11,5,2] [] Required := by
  refine priced 10001 [(611,p 0xcae520e250622394834518828c2),(534,p 0xbaa4a0e21061e314824418820c2),(76,p 0x174c941c394a1c318818c2),(77,p 0x134c841c314a1c318818c2),(76,p 0x4c9420314a1c318818c2)] ?_
  decide +kernel

theorem step10966 : Forces 15 137 12 [1,3,0,9,0,6,8,0,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step20560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20561⟩, True.intro⟩, step20562⟩, True.intro⟩, True.intro⟩, step20563⟩, step20564⟩, True.intro⟩, step20565⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4919 : Forces 15 137 11 [1,3,0,9,0,6,8,0,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step10960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10961⟩, True.intro⟩, step10962⟩, True.intro⟩, True.intro⟩, step10963⟩, step10964⟩, True.intro⟩, step10965⟩, step10966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4920 : Forces 15 137 11 [1,3,0,9,0,6,8,0,0,0,10,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x1d398b3aeae5a0e29062641483c718838c2),(3,p 0x1d398b32baa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step4921 : Forces 15 137 11 [1,3,0,9,0,6,8,0,0,0,0,10,5,2] [] Required := by
  refine priced 10002 [(204,p 0xebaeae520e29062641483c618830c2),(612,p 0xeb2baa4a0e25061e394824418820c2),(613,p 0xeaeaa64a0e21061e314824418820c2),(408,p 0x2a4a52)] ?_
  decide +kernel

theorem step2321 : Forces 15 137 10 [1,3,0,9,0,6,8,0,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step4914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4915⟩, True.intro⟩, step4916⟩, True.intro⟩, True.intro⟩, step4917⟩, step4918⟩, step4919⟩, step4920⟩, step4921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2322 : Forces 15 137 10 [1,3,0,0,9,6,8,0,0,0,0,0,5,2] [] Required := by
  refine priced 10000 [(192,p 0x3aebaeae5a0e29061282913c718838c2),(193,p 0x3aebacae520e250612829134618830c2),(192,p 0x3aebacae520e250612828f34518828c2),(961,p 0xeb2baa990838b1c318818c2)] ?_
  decide +kernel

theorem step4922 : Forces 15 137 11 [1,3,0,0,0,6,8,9,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aebac96940a49c4a4c44f34518828c2),(2,p 0x1d7575ca4a04a4e3cd24418820c2),(2,p 0xeaeaaa4a503491c318818c2)] ?_
  decide +kernel

theorem step4923 : Forces 15 137 11 [1,3,10,0,0,6,8,9,0,0,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step4924 : Forces 15 137 11 [1,3,0,10,0,6,8,9,0,0,0,0,5,2] [] Required := by
  refine priced 10005 [(455,p 0x1d75d64b4a0524e292622414834518828c2),(454,p 0xebabae525025271e314824418820c2),(455,p 0xebabaa525025271e314824418820c2)] ?_
  decide +kernel

theorem step4925 : Forces 15 137 11 [1,3,0,0,10,6,8,9,0,0,0,0,5,2] [] Required := by
  refine priced 9999 [(278,p 0x1d75d64b4a0524e292612929134618830c2),(555,p 0x1d75d5cb4a0524e252612928f2c518828c2),(278,p 0x3acaea9294091c318818c2),(278,p 0xeb2a9294891c318818c2)] ?_
  decide +kernel

theorem step4926 : Forces 15 137 11 [1,3,0,0,0,6,8,9,10,0,0,0,5,2] [] Required := by
  refine priced 10002 [(952,p 0xebab96a48a520528e44f24418820c2),(477,p 0x75d5cb52452903cd24418820c2),(476,p 0x3abaa52923491c318818c2)] ?_
  decide +kernel

theorem step10967 : Forces 15 137 12 [1,3,0,0,0,6,8,9,0,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96940a49c4a4c44f34518828c2),(2,p 0xeba5ad45ca4a04a4e3cd24418820c2),(2,p 0x1d2d6b2a4a503491c318818c2)] ?_
  decide +kernel

theorem step10968 : Forces 15 137 12 [1,3,11,0,0,6,8,9,0,10,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step10969 : Forces 15 137 12 [1,3,0,11,0,6,8,9,0,10,0,0,5,2] [] Required := by
  refine priced 10002 [(238,p 0xeba72d45cb4a0524e292622414834618830c2),(714,p 0xeba62d45ca4a04a4e252622314824418820c2),(238,p 0x75d2d6a2e525025271e314824418820c2),(239,p 0x75d2d6a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step10970 : Forces 15 137 12 [1,3,0,0,11,6,8,9,0,10,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step10971 : Forces 15 137 12 [1,3,0,0,0,6,8,9,11,10,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad044f34518828c2),(2,p 0x1d74b5a85ad23cd24418820c2),(2,p 0x3a5ad63491c318818c2)] ?_
  decide +kernel

theorem step10972 : Forces 15 137 12 [1,3,0,0,0,6,8,9,0,10,11,0,5,2] [] Required := by
  refine priced 10001 [(497,p 0xe9cc58e628b96940a49c524c44f34518828c2),(621,p 0xe9cc58c628b94940949c4a4c44d24418820c2),(124,p 0x3a73165494a04a4e3cb24418820c2),(124,p 0xe6304a523491c318818c2),(63,p 0xc6304a522c91c318818c2)] ?_
  decide +kernel

theorem step10973 : Forces 15 137 12 [1,3,0,0,0,6,8,9,0,10,0,11,5,2] [] Required := by
  refine priced 10002 [(476,p 0x74d5a8b94940a49c4a4c44f24418820c2),(953,p 0x3a62d454a4a04a4e44d24418820c2),(476,p 0x2d6b2a4a503491c318818c2)] ?_
  decide +kernel

theorem step4927 : Forces 15 137 11 [1,3,0,0,0,6,8,9,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step10967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10968⟩, step10969⟩, step10970⟩, True.intro⟩, True.intro⟩, True.intro⟩, step10971⟩, True.intro⟩, step10972⟩, step10973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4928 : Forces 15 137 11 [1,3,0,0,0,6,8,9,0,0,10,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x1d398b3ab96940a49c4a4c44f2c518828c2),(2,p 0x1d398b32b94940949c4a4c44d24418820c2),(1,p 0x318c2a4a522c91c318818c2)] ?_
  decide +kernel

theorem step4929 : Forces 15 137 11 [1,3,0,0,0,6,8,9,0,0,0,10,5,2] [] Required := by
  refine collision 6 8 11 14 17 ?_
  decide +kernel

theorem step2323 : Forces 15 137 10 [1,3,0,0,0,6,8,9,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step4922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4923⟩, step4924⟩, step4925⟩, True.intro⟩, True.intro⟩, True.intro⟩, step4926⟩, step4927⟩, step4928⟩, step4929⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
