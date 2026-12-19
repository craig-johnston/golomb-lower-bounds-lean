import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8705 : Forces 14 118 9 [1,0,0,3,0,0,7,0,5,0,0,4,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524b9483934472906962882),(2,p 0x1b6ca524a9283913c62904922082),(2,p 0x1b294a26420e3c629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step33697 : Forces 14 118 11 [1,8,0,3,0,0,7,0,5,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step33698 : Forces 14 118 11 [1,8,10,3,0,0,7,0,5,0,0,4,2] [] Required := by
  refine priced 11 [(1,p 0x6db2d492a520e4cf18a40a51852882942),(1,p 0xdae52924c841c79a2948)] ?_
  decide +kernel

theorem step33699 : Forces 14 118 11 [1,8,0,3,10,0,7,0,5,0,0,4,2] [] Required := by
  refine priced 4999 [(345,p 0x6db35492e520e4c8314398834518828c2),(172,p 0x6db2d492a4a0e44731439882c518828c2),(345,p 0x16b588420318c)] ?_
  decide +kernel

theorem step33700 : Forces 14 118 11 [1,8,0,3,0,10,7,0,5,0,0,4,2] [] Required := by
  refine priced 10005 [(119,p 0x6db354936520e29062649483c618830c2),(39,p 0x6db31492a4a0e25061e394834518828c2),(909,p 0x6db31492a4a0e25061e39482c418820c2),(40,p 0x6db2d492a4a0e25061e39482c418820c2),(237,p 0x6d52949264a0e21061a314824418820c2)] ?_
  decide +kernel

theorem step64434 : Forces 14 118 12 [1,8,0,3,0,0,7,10,5,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step64435 : Forces 14 118 12 [1,8,11,3,0,0,7,10,5,0,0,4,2] [] Required := by
  refine collision 1 4 6 9 22 ?_
  decide +kernel

theorem step64436 : Forces 14 118 12 [1,8,0,3,11,0,7,10,5,0,0,4,2] [] Required := by
  refine priced 4999 [(115,p 0x36d9aa48b520528e4c8314418834518828c2),(230,p 0x36d9aa48b520528e4c8314398834518828c2),(115,p 0x1b6cb52452904c831439882c518828c2),(57,p 0x1b6cb524529044731439882c518828c2)] ?_
  decide +kernel

theorem step64437 : Forces 14 118 12 [1,8,0,3,0,11,7,10,5,0,0,4,2] [] Required := by
  refine priced 7 [(1,p 0xdb65a9229481e39482c418820c2)] ?_
  decide +kernel

theorem step64438 : Forces 14 118 12 [1,8,0,3,0,0,7,10,5,11,0,4,2] [] Required := by
  refine priced 10001 [(545,p 0x1b356a1ab48b5a09a239482c518828c2),(91,p 0xd9ab50b5a499e39482c518828c2),(455,p 0xd9ab50b5a499e39482c418820c2),(182,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step64439 : Forces 14 118 12 [1,8,0,3,0,0,7,10,5,0,11,4,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step33701 : Forces 14 118 11 [1,8,0,3,0,0,7,10,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step64434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64435⟩, True.intro⟩, step64436⟩, step64437⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64438⟩, step64439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33702 : Forces 14 118 11 [1,8,0,3,0,0,7,0,5,10,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c99e39482c518828c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step64440 : Forces 14 118 12 [1,8,0,3,0,0,7,0,5,0,10,4,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step64441 : Forces 14 118 12 [1,8,11,3,0,0,7,0,5,0,10,4,2] [] Required := by
  refine collision 2 4 10 12 14 ?_
  decide +kernel

theorem step64442 : Forces 14 118 12 [1,8,0,3,11,0,7,0,5,0,10,4,2] [] Required := by
  refine collision 3 5 10 12 14 ?_
  decide +kernel

theorem step64443 : Forces 14 118 12 [1,8,0,3,0,11,7,0,5,0,10,4,2] [] Required := by
  refine priced 7 [(1,p 0x1b2d492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step64444 : Forces 14 118 12 [1,8,0,3,0,0,7,11,5,0,10,4,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step64445 : Forces 14 118 12 [1,8,0,3,0,0,7,0,5,11,10,4,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step33703 : Forces 14 118 11 [1,8,0,3,0,0,7,0,5,0,10,4,2] [] Required := by
  refine splitGap ?_ step64440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64441⟩, True.intro⟩, step64442⟩, step64443⟩, True.intro⟩, step64444⟩, True.intro⟩, step64445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17911 : Forces 14 118 10 [1,8,0,3,0,0,7,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step33697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33698⟩, True.intro⟩, step33699⟩, step33700⟩, True.intro⟩, step33701⟩, True.intro⟩, step33702⟩, step33703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8706 : Forces 14 118 9 [1,8,0,3,0,0,7,0,5,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step17911
  decide +kernel

theorem step8707 : Forces 14 118 9 [1,0,8,3,0,0,7,0,5,0,0,4,2] [] Required := by
  refine priced 10001 [(758,p 0xdb66a925ca41c9a2394818a3162882),(75,p 0xdb662924c941c99e314814a3122082),(76,p 0x6d5294926420e3cd14a4122082),(455,p 0x6d5294926420e3cb14a4122082),(75,p 0x6ca528990838f14a50e1882)] ?_
  decide +kernel

theorem step8708 : Forces 14 118 9 [1,0,0,3,8,0,7,0,5,0,0,4,2] [] Required := by
  refine priced 5002 [(435,p 0xdb66a925ca41c99062873106962882),(217,p 0x1b294a26420e3c631438e1882)] ?_
  decide +kernel

theorem step8709 : Forces 14 118 9 [1,0,0,3,0,8,7,0,5,0,0,4,2] [] Required := by
  refine priced 10003 [(135,p 0xdb66a926ca41c520c4c929089e3882),(33,p 0xdb66a925ca41c4a0c44829079a3082),(34,p 0xdb66a925ca41c4a0c4472906962882),(34,p 0xdb66a9254941c4a0c4472906962882),(673,p 0xdb66a9254941c4a0c3c72905922082),(337,p 0xdae52924c941c4a0c3462904922082)] ?_
  decide +kernel

theorem step8710 : Forces 14 118 9 [1,0,0,3,0,0,7,8,5,0,0,4,2] [] Required := by
  refine priced 10006 [(233,p 0xdb66a9235481aa3974c929079a3082),(465,p 0xdb66a922d4814a3934472906962882),(232,p 0x36a94a4912c52904922082),(233,p 0xd94a50f2c529048e1882)] ?_
  decide +kernel

theorem step8711 : Forces 14 118 9 [1,0,0,3,0,0,7,0,5,8,0,4,2] [] Required := by
  refine priced 10001 [(19,p 0xd9ab50d5a4d9483934c929079a3082),(651,p 0xd9ab50d5a4b9483934472906962882),(10,p 0xd9ab50d5a4a9283933c72905922082),(19,p 0x6cd5a8a9283933c62904922082),(340,p 0x6cd5a8a9283913c62904922082),(9,p 0x6cd5a899283913c62904922082),(142,p 0x6cb5a899283913462904922082),(19,p 0xd5ac99283912c52904922082),(113,p 0xd5ac421018c60a1082),(571,p 0xa1082)] ?_
  decide +kernel

theorem step8712 : Forces 14 118 9 [1,0,0,3,0,0,7,0,5,0,8,4,2] [] Required := by
  refine priced 10001 [(495,p 0x6cd524b9483934472906962882),(446,p 0x6cd524a9283933c72905922082),(49,p 0x6cb52499283933c72905922082),(248,p 0xa528990838f2c529048e1882),(297,p 0x990838f2c529048a1082)] ?_
  decide +kernel

theorem step3626 : Forces 14 118 8 [1,0,0,3,0,0,7,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step8705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8706⟩, step8707⟩, True.intro⟩, step8708⟩, step8709⟩, True.intro⟩, step8710⟩, True.intro⟩, step8711⟩, step8712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3627 : Forces 14 118 8 [1,0,0,3,0,0,0,7,5,0,0,4,2] [] Required := by
  refine priced 9996 [(29,p 0x1b6cd5246a905534c829069a3082),(612,p 0x1b6cd5246a905534482906962882),(146,p 0x1b5ca52452904d33462905922082),(58,p 0x1b5ca52452904d13462905922082),(146,p 0xdae52924d13462904922082),(204,p 0xdaa52924d13452904922082),(146,p 0x62d618c60a1082)] ?_
  decide +kernel

theorem step3628 : Forces 14 118 8 [1,0,0,3,0,0,0,0,5,7,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x1b356a1ab4975534472906962882),(1,p 0xd9ab5154d13c62904922082)] ?_
  decide +kernel

theorem step3629 : Forces 14 118 8 [1,0,0,3,0,0,0,0,5,0,7,4,2] [] Required := by
  refine priced 10001 [(108,p 0xd9aa4975534472906962882),(591,p 0xd9aa4954d33c72905962882),(54,p 0xd9aa4954d33c72905922082),(322,p 0xd98a4954d33c72905922082),(54,p 0xd98a4954d13462905922082),(296,p 0x133cd2c529048a1082),(618,p 0x4cf18c60a1082)] ?_
  decide +kernel

theorem step764 : Forces 14 118 6 [1,0,0,3,0,0,0,0,0,5,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x366ad46d75534472906962882),(1,p 0x366ad45554d13c62904922082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step765 : Forces 14 118 6 [1,0,0,3,0,0,0,0,0,0,5,4,2] [] Required := by
  refine priced 10001 [(208,p 0x1b6db5534482906962882),(104,p 0x1b6d75534482906962882),(53,p 0x1b6d75534472906962882),(104,p 0x1b6d74d34472906962882),(156,p 0x1b5d34d13c72905922082),(469,p 0x1b5d34d13462905922082),(156,p 0x1b5534d13462904922082),(469,p 0x4d13cd14a50a1082),(312,p 0x1344f18c60a1082)] ?_
  decide +kernel

theorem step347 : Forces 14 118 5 [1,0,0,0,3,0,0,0,0,0,0,0,2] [4] Required := by
  refine priced 58 [(4,p 0x1b6db6d755320c51e6962882),(2,p 0x1b6db5554d11cc51a4922082),(2,p 0x1b6d54d344f18c51238e1882),(3,p 0x358c0a1082)] ?_
  decide +kernel

theorem step1641 : Forces 14 118 7 [1,4,0,0,3,0,0,0,0,0,0,0,2] [6] Required := by
  refine priced 58 [(4,p 0xdb6db6baa990628f34518828c2),(2,p 0xdb6daaaa688e628d24418820c2),(2,p 0xdb6aa69a278c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step1642 : Forces 14 118 7 [1,4,6,0,3,0,0,0,0,0,0,0,2] [] Required := by
  refine priced 10000 [(308,p 0x6db6db5d54c831478c41852082902),(230,p 0x6db6d755544831468c41852082902),(231,p 0x6db6d755344831468c41852082902),(231,p 0x6db6d755344831458a41852082902),(154,p 0x6db5534d13c63142108),(1384,p 0xdaeaa689e318c)] ?_
  decide +kernel

theorem step1643 : Forces 14 118 7 [1,4,0,6,3,0,0,0,0,0,0,0,2] [] Required := by
  refine priced 10001 [(222,p 0x6db6db5d54c8314418834618830c2),(445,p 0x6db6db5d54c8314398834518828c2),(222,p 0x6db6db5d34c8314398834518828c2),(74,p 0x6db65755344731431882c518828c2),(667,p 0x1b2d6b2239ce)] ?_
  decide +kernel

theorem step1644 : Forces 14 118 7 [1,4,0,0,3,6,0,0,0,0,0,0,2] [] Required := by
  refine priced 9997 [(554,p 0x6db6db65524e612728f34618830c2),(97,p 0x6db6db5d324e612728f34618830c2),(326,p 0x6db6d54d120e610728d24318818c2),(228,p 0x6db5d54d11ce60e72891c318818c2),(65,p 0x36baa9a239ce1c318818c2)] ?_
  decide +kernel

theorem step3630 : Forces 14 118 8 [1,4,0,0,3,0,6,0,0,0,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db6db5ca41c990628f34518828c2),(2,p 0x6db6d554941c88e628d24418820c2),(2,p 0x6db5534c841c78c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step3631 : Forces 14 118 8 [1,4,7,0,3,0,6,0,0,0,0,0,2] [] Required := by
  refine priced 50 [(2,p 0x36db6dae520e4c831478c41852082902),(3,p 0x36db6baa4a0e44831468a41852082902),(1,p 0x36daa9a6420e3c63142108),(6,p 0x1b5d54c8420318c)] ?_
  decide +kernel

theorem step3632 : Forces 14 118 8 [1,4,0,7,3,0,6,0,0,0,0,0,2] [] Required := by
  refine priced 49 [(1,p 0x36db6dae520e4c8314418834518828c2),(3,p 0x36db6dae520e4c8314398834518828c2),(1,p 0x36db6aa64a0e44831439882c518828c2),(1,p 0x1b2d6b264210)] ?_
  decide +kernel

theorem step3633 : Forces 14 118 8 [1,4,0,0,3,7,6,0,0,0,0,0,2] [] Required := by
  refine priced 10003 [(323,p 0x36db6db65a0e29061482913c718838c2),(80,p 0x36db6dae5a0e29061282913c718838c2),(81,p 0x36db6dae520e25061282913c618830c2),(242,p 0x1b6d7553210710830b1c318818c2),(726,p 0xdb6baa890838b1c318818c2),(242,p 0x6cb5ac4a52)] ?_
  decide +kernel

theorem step8713 : Forces 14 118 9 [1,4,0,0,3,0,6,7,0,0,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36db6d96940a49c990628f34518828c2),(2,p 0x36db6a94940949c88e628d24418820c2),(2,p 0x1b6d54c94a078c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step8714 : Forces 14 118 9 [1,4,8,0,3,0,6,7,0,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step8715 : Forces 14 118 9 [1,4,0,8,3,0,6,7,0,0,0,0,2] [] Required := by
  refine priced 10000 [(843,p 0x1b6db6cb4a0524e4c8314398834518828c2),(121,p 0x1b6db5494a04a4e448314398834518828c2),(120,p 0x6db55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step8716 : Forces 14 118 9 [1,4,0,0,3,8,6,7,0,0,0,0,2] [] Required := by
  refine priced 58 [(4,p 0xdb6db65a50292712930f34518828c2),(2,p 0x6db6d5292812938d24418820c2),(2,p 0x36daa99294091c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step8717 : Forces 14 118 9 [1,4,0,0,3,0,6,7,8,0,0,0,2] [] Required := by
  refine priced 9999 [(303,p 0x1b6db354918a40b51c992628f2c518828c2),(424,p 0x1b6db2d4914a40a51c992628f2c518828c2),(303,p 0x1b6db2d4914a40a51c992628d2c518828c2),(243,p 0xdae52941c318818c2),(1030,p 0x325ad6)] ?_
  decide +kernel

theorem step8718 : Forces 14 118 9 [1,4,0,0,3,0,6,7,0,8,0,0,2] [] Required := by
  refine priced 10000 [(377,p 0x1b6cd5a8d96940a49c992628f2c518828c2),(566,p 0x1b6cd5a8b94940a49c890628d2c518828c2),(189,p 0x1b6cd5a8a94940949c890628b24318818c2),(189,p 0xdb66ad45494a0890628b24318818c2)] ?_
  decide +kernel

theorem step8719 : Forces 14 118 9 [1,4,0,0,3,0,6,7,0,0,8,0,2] [] Required := by
  refine priced 10000 [(476,p 0x1b358b36c96940a49c992628f2c518828c2),(476,p 0x1b358b36b96940a49c890628d2c518828c2),(477,p 0xd9ac5974c94a078e628b1c318818c2)] ?_
  decide +kernel

theorem step17912 : Forces 14 118 10 [1,4,0,0,3,0,6,7,0,0,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step17913 : Forces 14 118 10 [1,4,9,0,3,0,6,7,0,0,0,8,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step17914 : Forces 14 118 10 [1,4,0,9,3,0,6,7,0,0,0,8,2] [] Required := by
  refine priced 9999 [(690,p 0x6db6cb4a0524e4c8314418834518828c2),(344,p 0x6db5ca4a04a4e44731431882c518828c2),(345,p 0x16b5894a4318c)] ?_
  decide +kernel

theorem step17915 : Forces 14 118 10 [1,4,0,0,3,9,6,7,0,0,0,8,2] [] Required := by
  refine priced 10001 [(248,p 0x6db6cc4a0524e252612928f34618828c2),(249,p 0x6db6cb4a0524e252612928f2c518828c2),(404,p 0x1b6d7292812938d2c518828c2),(31,p 0xdb6a94940b1c318818c2),(31,p 0xdb2a92940b1c318818c2),(341,p 0xdaea92940b1c318818c2),(31,p 0xdae992940b1c318818c2),(31,p 0xdae99294091c318818c2)] ?_
  decide +kernel

theorem step17916 : Forces 14 118 10 [1,4,0,0,3,0,6,7,9,0,0,8,2] [] Required := by
  refine priced 9998 [(769,p 0x6db354916a40a51c992628f34518828c2),(385,p 0x1b54a52478c628b1c318818c2),(384,p 0x6d529490c630b1c318818c2)] ?_
  decide +kernel

theorem step17917 : Forces 14 118 10 [1,4,0,0,3,0,6,7,0,9,0,8,2] [] Required := by
  refine priced 10002 [(196,p 0x6cd5a8d96940b49c99262912c518828c2),(784,p 0x6cd5a8b94940a49c890628d2c518828c2),(393,p 0x6cd5a8a94940949c890628b1c318818c2)] ?_
  decide +kernel

theorem step64446 : Forces 14 118 12 [1,4,0,0,3,0,6,7,0,0,9,8,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step64447 : Forces 14 118 12 [1,4,11,0,3,0,6,7,0,0,9,8,2] [] Required := by
  refine priced 11 [(1,p 0x1b5ca4a0524e44831468a41852082902),(1,p 0x175494a04a4e3c73142908)] ?_
  decide +kernel

theorem step64448 : Forces 14 118 12 [1,4,0,11,3,0,6,7,0,0,9,8,2] [] Required := by
  refine priced 9999 [(690,p 0x1b6cb4a0524e4c8314418834518828c2),(115,p 0x1b5ca4a04a4e4c831439882c518828c2),(229,p 0x1b5ca4a04a4e44731431882c518828c2)] ?_
  decide +kernel

theorem step64449 : Forces 14 118 12 [1,4,0,0,3,11,6,7,0,0,9,8,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step64450 : Forces 14 118 12 [1,4,0,0,3,0,6,7,11,0,9,8,2] [] Required := by
  refine priced 9999 [(833,p 0x1b354916a40a51c992628f2c518828c2),(417,p 0xa52878c628b1c318818c2),(417,p 0x294a0c630b1c318818c2)] ?_
  decide +kernel

theorem step111375 : Forces 14 118 13 [1,4,0,0,3,0,6,7,0,11,9,8,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step111376 : Forces 14 118 13 [1,4,12,0,3,0,6,7,0,11,9,8,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step111377 : Forces 14 118 13 [1,4,0,12,3,0,6,7,0,11,9,8,2] [] Required := by
  refine priced 49 [(4,p 0x6cb4a0524e4c8314398834518828c2),(1,p 0x54a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step111378 : Forces 14 118 13 [1,4,0,0,3,12,6,7,0,11,9,8,2] [] Required := by
  refine collision 4 8 9 12 28 ?_
  decide +kernel

theorem step111379 : Forces 14 118 13 [1,4,0,0,3,0,6,7,12,11,9,8,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step64451 : Forces 14 118 12 [1,4,0,0,3,0,6,7,0,11,9,8,2] [] Required := by
  refine splitGap ?_ step111375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111376⟩, step111377⟩, True.intro⟩, step111378⟩, True.intro⟩, True.intro⟩, step111379⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33704 : Forces 14 118 11 [1,4,0,0,3,0,6,7,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step64446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64447⟩, step64448⟩, True.intro⟩, step64449⟩, True.intro⟩, True.intro⟩, step64450⟩, step64451⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17918 : Forces 14 118 10 [1,4,0,0,3,0,6,7,0,0,9,8,2] [] Required := by
  refine advance 11 13 ?_ step33704
  decide +kernel

theorem step8720 : Forces 14 118 9 [1,4,0,0,3,0,6,7,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step17912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17913⟩, step17914⟩, True.intro⟩, step17915⟩, True.intro⟩, True.intro⟩, step17916⟩, step17917⟩, step17918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3634 : Forces 14 118 8 [1,4,0,0,3,0,6,7,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step8713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8714⟩, step8715⟩, True.intro⟩, step8716⟩, True.intro⟩, True.intro⟩, step8717⟩, step8718⟩, step8719⟩, step8720⟩, True.intro⟩
  decide +kernel

theorem step3635 : Forces 14 118 8 [1,4,0,0,3,0,6,0,7,0,0,0,2] [] Required := by
  refine priced 11 [(1,p 0x36db66a925ca41c992628f34518828c2),(1,p 0x6cb5ac18c6)] ?_
  decide +kernel

theorem step8721 : Forces 14 118 9 [1,4,0,0,3,0,6,0,0,7,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36d9ab51b5ca41c990628f34518828c2),(2,p 0x36d9ab51554941c88e628d24418820c2),(2,p 0xd9ab5934c841c78c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step8722 : Forces 14 118 9 [1,4,8,0,3,0,6,0,0,7,0,0,2] [] Required := by
  refine priced 9998 [(294,p 0x1b6cd5a8dae520e4c831478c41852082902),(221,p 0x1b6cd5a8dae520e44831468a41852082902),(514,p 0x1b6cd5a8baa520e44831468a41852082902),(147,p 0x1b6cb5a8aa2420e3c73142108),(662,p 0xd96b59321081a318a)] ?_
  decide +kernel

theorem step8723 : Forces 14 118 9 [1,4,0,8,3,0,6,0,0,7,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x1b6cd5a8dae520e4c8314398834518828c2),(1,p 0x1b6cd5a8aaa4a0e447314318824418820c2)] ?_
  decide +kernel

theorem step8724 : Forces 14 118 9 [1,4,0,0,3,8,6,0,0,7,0,0,2] [] Required := by
  refine priced 10000 [(476,p 0x1b6cd5a8db65a0e29061482913c718838c2),(953,p 0x6db2d6a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step8725 : Forces 14 118 9 [1,4,0,0,3,0,6,8,0,7,0,0,2] [] Required := by
  refine priced 10000 [(377,p 0x1b6cd5a8d96940a49c992628f2c518828c2),(566,p 0x1b6cd5a8b94940a49c890628d2c518828c2),(189,p 0x1b6cd5a8a94940949c890628b24318818c2),(189,p 0xdb66ad45494a0890628b24318818c2)] ?_
  decide +kernel

theorem step8726 : Forces 14 118 9 [1,4,0,0,3,0,6,0,8,7,0,0,2] [] Required := by
  refine priced 5002 [(435,p 0x1b6cd5a86ad25ca41c990628f34518828c2),(217,p 0x366ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step8727 : Forces 14 118 9 [1,4,0,0,3,0,6,0,0,7,8,0,2] [] Required := by
  refine priced 10000 [(652,p 0x1b358b1ac51b5ca41c990628f34518828c2),(109,p 0x1b358b1ac51b5ca41c890628d2c518828c2),(54,p 0x1b358b1ac51754a41c890628b2c518828c2),(218,p 0x1b358b1ac5154c841c78e628b24318818c2),(163,p 0x1b358b1ac5154c841c78e628b1c318818c2),(217,p 0x1b358b1ac51344841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step17919 : Forces 14 118 10 [1,4,0,0,3,0,6,0,0,7,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step17920 : Forces 14 118 10 [1,4,9,0,3,0,6,0,0,7,0,8,2] [] Required := by
  refine priced 10004 [(224,p 0x6cd5a8dae520e4c931478c41852082902),(149,p 0x6cd5a8dae520e4c831478c41852082902),(75,p 0x6cd5a8dae520e44831468a41852082902),(448,p 0x6cd5a8baa520e44831468a41852082902),(597,p 0x6cb5a8aa6420e3c73142908)] ?_
  decide +kernel

theorem step17921 : Forces 14 118 10 [1,4,0,9,3,0,6,0,0,7,0,8,2] [] Required := by
  refine priced 9999 [(69,p 0x6cd5a8dae520e4c8314418834518828c2),(552,p 0x6cd5a8dae520e4c8314398834518828c2),(69,p 0x6cd5a8baa4a0e4c8314398834518828c2),(344,p 0x6cd5a8baa4a0e44731439882c518828c2),(621,p 0x5ad64c8420318c),(276,p 0xb5ac4210)] ?_
  decide +kernel

theorem step17922 : Forces 14 118 10 [1,4,0,0,3,9,6,0,0,7,0,8,2] [] Required := by
  refine priced 10001 [(323,p 0x6cd5a8db65a0e29061482913c718838c2),(322,p 0x6cd5a8dae520e250610828f34518828c2),(323,p 0x1b316a2a890838b1c318818c2),(322,p 0x192d6a2689083891c318818c2)] ?_
  decide +kernel

theorem step17923 : Forces 14 118 10 [1,4,0,0,3,0,6,9,0,7,0,8,2] [] Required := by
  refine priced 9999 [(47,p 0x6cd5a8d9a940b49ca94629144718838c2),(330,p 0x6cd5a8d96940a49c990628f2c518828c2),(519,p 0x6cd5a8b94940a49c890628d2c518828c2),(330,p 0x6cd5a8a94940949c890628b24318818c2),(95,p 0x3662d45494a088e628b1c318818c2)] ?_
  decide +kernel

theorem step17924 : Forces 14 118 10 [1,4,0,0,3,0,6,0,9,7,0,8,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step17925 : Forces 14 118 10 [1,4,0,0,3,0,6,0,0,7,9,8,2] [] Required := by
  refine priced 9999 [(833,p 0x1b5ca41c890628f2c518828c2),(834,p 0x1544841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step8728 : Forces 14 118 9 [1,4,0,0,3,0,6,0,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step17919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17920⟩, step17921⟩, True.intro⟩, step17922⟩, True.intro⟩, step17923⟩, step17924⟩, True.intro⟩, step17925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3636 : Forces 14 118 8 [1,4,0,0,3,0,6,0,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step8721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8722⟩, step8723⟩, True.intro⟩, step8724⟩, True.intro⟩, step8725⟩, step8726⟩, True.intro⟩, step8727⟩, step8728⟩, True.intro⟩
  decide +kernel

theorem step8729 : Forces 14 118 9 [1,4,0,0,3,0,6,0,0,0,7,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166db5ca41c990628f34518828c2),(2,p 0x366b166d554941c88e628d24418820c2),(2,p 0x366b165534c841c78c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step8730 : Forces 14 118 9 [1,4,8,0,3,0,6,0,0,0,7,0,2] [] Required := by
  refine priced 33 [(1,p 0x1b358b36dae520e4c931478c41852082902),(2,p 0x1b358b36baa4a0e44831468a41852082902),(2,p 0x1b358b2eaa6420e3c73142908),(2,p 0xd630aa64210),(1,p 0xc6304a52)] ?_
  decide +kernel

theorem step8731 : Forces 14 118 9 [1,4,0,8,3,0,6,0,0,0,7,0,2] [] Required := by
  refine priced 10004 [(65,p 0x1b358b36dae520e4c931449883c718838c2),(781,p 0x1b358b36dae520e4c8314398834518828c2),(130,p 0x1b358b36aa64a0e44731431882c518828c2),(48,p 0x366b1655344841c78e628631018c6)] ?_
  decide +kernel

theorem step8732 : Forces 14 118 9 [1,4,0,0,3,8,6,0,0,0,7,0,2] [] Required := by
  refine priced 4999 [(225,p 0x1b358b36dae520e25061282913c618830c2),(16,p 0x1b358b36daa4a0e210610828f34618830c2),(161,p 0xd9ac59b5d3250710830d1c318818c2),(16,p 0x6cd62cdaa990838b1c318818c2),(434,p 0x6cd62cbaa990838b1c318818c2),(16,p 0x6cd62cba6890838b1c318818c2)] ?_
  decide +kernel

theorem step8733 : Forces 14 118 9 [1,4,0,0,3,0,6,8,0,0,7,0,2] [] Required := by
  refine priced 10000 [(476,p 0x1b358b36d96940b49c992628f2c518828c2),(476,p 0x1b358b36b94940949c890628d2c518828c2),(477,p 0xd9ac5974c94a078e628b1c318818c2)] ?_
  decide +kernel

theorem step8734 : Forces 14 118 9 [1,4,0,0,3,0,6,0,8,0,7,0,2] [] Required := by
  refine priced 11 [(1,p 0x1b358b366a925ca41c992628f34518828c2),(1,p 0xc63018c6)] ?_
  decide +kernel

theorem step8735 : Forces 14 118 9 [1,4,0,0,3,0,6,0,0,8,7,0,2] [] Required := by
  refine priced 10000 [(652,p 0x1b358b1ac51b5ca41c990628f34518828c2),(109,p 0x1b358b1ac51b5ca41c890628d2c518828c2),(54,p 0x1b358b1ac51754a41c890628b2c518828c2),(218,p 0x1b358b1ac5154c841c78e628b24318818c2),(163,p 0x1b358b1ac5154c841c78e628b1c318818c2),(217,p 0x1b358b1ac51344841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step17926 : Forces 14 118 10 [1,4,0,0,3,0,6,0,0,0,7,8,2] [9] Required := by
  refine priced 58 [(4,p 0x6db5ca41c990628f34518828c2),(2,p 0x6d554941c88e628d24418820c2),(2,p 0x5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step17927 : Forces 14 118 10 [1,4,9,0,3,0,6,0,0,0,7,8,2] [] Required := by
  refine priced 10000 [(769,p 0x36daa4a0e44831468a41852082902),(1539,p 0x2e9a6420e3c63142908),(769,p 0x4a52)] ?_
  decide +kernel

theorem step17928 : Forces 14 118 10 [1,4,0,9,3,0,6,0,0,0,7,8,2] [] Required := by
  refine priced 9999 [(69,p 0x36dae520e4c8314418834518828c2),(552,p 0x36dae520e4c8314398834518828c2),(69,p 0x36baa4a0e4c8314398834518828c2),(344,p 0x36baa4a0e44731439882c518828c2),(276,p 0x154c8420318c),(345,p 0x4c8420318c),(276,p 0x4210)] ?_
  decide +kernel

theorem step17929 : Forces 14 118 10 [1,4,0,0,3,9,6,0,0,0,7,8,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step17930 : Forces 14 118 10 [1,4,0,0,3,0,6,9,0,0,7,8,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step64452 : Forces 14 118 12 [1,4,0,0,3,0,6,0,9,0,7,8,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step64453 : Forces 14 118 12 [1,4,11,0,3,0,6,0,9,0,7,8,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step64454 : Forces 14 118 12 [1,4,0,11,3,0,6,0,9,0,7,8,2] [] Required := by
  refine priced 10000 [(63,p 0x1b35492e520e4c931449883c718838c2),(820,p 0x1b35492e520e4c8314398834518828c2),(95,p 0x172949264a0e44731439882c518828c2)] ?_
  decide +kernel

theorem step64455 : Forces 14 118 12 [1,4,0,0,3,11,6,0,9,0,7,8,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step64456 : Forces 14 118 12 [1,4,0,0,3,0,6,11,9,0,7,8,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step64457 : Forces 14 118 12 [1,4,0,0,3,0,6,0,9,11,7,8,2] [] Required := by
  refine priced 10001 [(376,p 0x5ca41c990628f2c518828c2),(422,p 0x54a41c990628f2c518828c2),(94,p 0x4c941c88e628d24418820c2),(235,p 0x4c941c88e628b24418820c2),(141,p 0x4c841c88e62891c318818c2),(47,p 0x4c841c78c62891c318818c2),(93,p 0x21080e63091c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step33705 : Forces 14 118 11 [1,4,0,0,3,0,6,0,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step64452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64453⟩, step64454⟩, True.intro⟩, step64455⟩, True.intro⟩, step64456⟩, True.intro⟩, step64457⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17931 : Forces 14 118 10 [1,4,0,0,3,0,6,0,9,0,7,8,2] [] Required := by
  refine advance 11 13 ?_ step33705
  decide +kernel

theorem step17932 : Forces 14 118 10 [1,4,0,0,3,0,6,0,0,9,7,8,2] [] Required := by
  refine priced 9999 [(833,p 0x1b5ca41c890628f2c518828c2),(834,p 0x1544841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step8736 : Forces 14 118 9 [1,4,0,0,3,0,6,0,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step17926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17927⟩, step17928⟩, True.intro⟩, step17929⟩, True.intro⟩, step17930⟩, step17931⟩, step17932⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3637 : Forces 14 118 8 [1,4,0,0,3,0,6,0,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step8729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8730⟩, step8731⟩, True.intro⟩, step8732⟩, True.intro⟩, step8733⟩, step8734⟩, step8735⟩, True.intro⟩, step8736⟩, True.intro⟩
  decide +kernel

end Pure14L118
