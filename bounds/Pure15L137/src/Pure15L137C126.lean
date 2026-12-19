import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5194 : Forces 15 137 11 [1,3,0,9,0,6,0,0,0,0,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d7595d524e622394834518828c2),(2,p 0x1d5d755320e61e314824418820c2),(2,p 0x5d5553447398314a1c318818c2)] ?_
  decide +kernel

theorem step5195 : Forces 15 137 11 [1,3,10,9,0,6,0,0,0,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

theorem step5196 : Forces 15 137 11 [1,3,0,9,10,6,0,0,0,0,0,8,5,2] [] Required := by
  refine priced 42 [(1,p 0xebacaea92730939441c834618830c2),(2,p 0xebacaea92730839439c834518828c2),(1,p 0xebabaaa92730839439c834518828c2)] ?_
  decide +kernel

theorem step5197 : Forces 15 137 11 [1,3,0,9,0,6,10,0,0,0,0,8,5,2] [] Required := by
  refine priced 10003 [(323,p 0xebaeae520e29062641483c618830c2),(967,p 0xeb2aaa4a0e21061e314824418820c2),(645,p 0x2a4a52)] ?_
  decide +kernel

theorem step11772 : Forces 15 137 12 [1,3,0,9,0,6,0,10,0,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xebac96941524e622394834518828c2),(2,p 0xeaeb94941320e61e314824418820c2),(2,p 0x2eaaa4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step11773 : Forces 15 137 12 [1,3,11,9,0,6,0,10,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step11774 : Forces 15 137 12 [1,3,0,9,11,6,0,10,0,0,0,8,5,2] [] Required := by
  refine priced 9999 [(172,p 0x75d74c4a0a94730939441c834618830c2),(173,p 0x75d64b4a0a94730939441c834618830c2),(172,p 0x75d64b4a0a92730939441c834618830c2),(345,p 0x75d64b4a0992730839441c834618828c2)] ?_
  decide +kernel

theorem step11775 : Forces 15 137 12 [1,3,0,9,0,6,11,10,0,0,0,8,5,2] [] Required := by
  refine priced 10002 [(833,p 0x75954a4a0524e252622394824418820c2),(834,p 0x3acaa525025271e314824418820c2)] ?_
  decide +kernel

theorem step21749 : Forces 15 137 13 [1,3,0,9,0,6,0,10,11,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e622394834518828c2),(2,p 0x7572d4914a41320e61e314824418820c2),(2,p 0xbaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step21750 : Forces 15 137 13 [1,3,12,9,0,6,0,10,11,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step21751 : Forces 15 137 13 [1,3,0,9,12,6,0,10,11,0,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step21752 : Forces 15 137 13 [1,3,0,9,0,6,12,10,11,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xeae5a9229481e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step36322 : Forces 15 137 15 [1,3,0,9,0,6,0,10,11,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step36323 : Forces 15 137 15 [1,3,14,9,0,6,0,10,11,12,0,8,5,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step36324 : Forces 15 137 15 [1,3,0,9,14,6,0,10,11,12,0,8,5,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step36325 : Forces 15 137 15 [1,3,0,9,0,6,14,10,11,12,0,8,5,2] [] Required := by
  refine priced 9996 [(333,p 0x74e5a872d2316826414834618830c2),(111,p 0x3a6ad42d691e314824418820c2),(889,p 0x1d2d6a1e314824418820c2)] ?_
  decide +kernel

theorem step36326 : Forces 15 137 15 [1,3,0,9,0,6,0,10,11,12,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step31055 : Forces 15 137 14 [1,3,0,9,0,6,0,10,11,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step36322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36323⟩, True.intro⟩, step36324⟩, True.intro⟩, step36325⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36326⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21753 : Forces 15 137 13 [1,3,0,9,0,6,0,10,11,12,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31055
  decide +kernel

theorem step21754 : Forces 15 137 13 [1,3,0,9,0,6,0,10,11,0,12,8,5,2] [] Required := by
  refine priced 9998 [(217,p 0x1d394918a41528e626414834618830c2),(218,p 0x1d314916a41324e622394834518828c2),(217,p 0x192d4914a41320e61e314824418820c2),(652,p 0x172d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step11776 : Forces 15 137 12 [1,3,0,9,0,6,0,10,11,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step21749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21750⟩, True.intro⟩, step21751⟩, True.intro⟩, step21752⟩, True.intro⟩, True.intro⟩, step21753⟩, step21754⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21755 : Forces 15 137 13 [1,3,0,9,0,6,0,10,0,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step21756 : Forces 15 137 13 [1,3,12,9,0,6,0,10,0,11,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step21757 : Forces 15 137 13 [1,3,0,9,12,6,0,10,0,11,0,8,5,2] [] Required := by
  refine priced 10000 [(172,p 0x3a72d474c4a0a94730939441c834618830c2),(345,p 0x3a72d464b4a0a94730939441c834618830c2),(173,p 0x3a72d464b4a0a92730839439c834618830c2),(172,p 0x3a72d464b4a0992730839439c834518828c2)] ?_
  decide +kernel

theorem step21758 : Forces 15 137 13 [1,3,0,9,0,6,12,10,0,11,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1d316a2a525025271e314824418820c2),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step36327 : Forces 15 137 15 [1,3,0,9,0,6,0,10,12,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step36328 : Forces 15 137 15 [1,3,14,9,0,6,0,10,12,11,0,8,5,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step36329 : Forces 15 137 15 [1,3,0,9,14,6,0,10,12,11,0,8,5,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step36330 : Forces 15 137 15 [1,3,0,9,0,6,14,10,12,11,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1d316a1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step36331 : Forces 15 137 15 [1,3,0,9,0,6,0,10,12,11,14,8,5,2] [] Required := by
  refine collision 7 9 10 12 22 ?_
  decide +kernel

theorem step31056 : Forces 15 137 14 [1,3,0,9,0,6,0,10,12,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step36327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36328⟩, True.intro⟩, step36329⟩, True.intro⟩, step36330⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36331⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21759 : Forces 15 137 13 [1,3,0,9,0,6,0,10,12,11,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31056
  decide +kernel

theorem step21760 : Forces 15 137 13 [1,3,0,9,0,6,0,10,0,11,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step11777 : Forces 15 137 12 [1,3,0,9,0,6,0,10,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step21755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21756⟩, True.intro⟩, step21757⟩, True.intro⟩, step21758⟩, True.intro⟩, step21759⟩, True.intro⟩, step21760⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11778 : Forces 15 137 12 [1,3,0,9,0,6,0,10,0,0,11,8,5,2] [] Required := by
  refine priced 9997 [(376,p 0x3ae98941528e626414834618830c2),(54,p 0x3ab94941324e61e314824418820c2),(269,p 0x32b94941320e61e314824418820c2),(215,p 0x32a94941320e61e314824418820c2),(108,p 0x32a92941320e61e314824418820c2),(53,p 0x2ea92941320e61e314824418820c2),(215,p 0x2ea92941120e61a314824418820c2)] ?_
  decide +kernel

theorem step5198 : Forces 15 137 11 [1,3,0,9,0,6,0,10,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step11772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11773⟩, True.intro⟩, step11774⟩, True.intro⟩, step11775⟩, True.intro⟩, step11776⟩, step11777⟩, step11778⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11779 : Forces 15 137 12 [1,3,0,9,0,6,0,0,10,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925d524e622394834518828c2),(2,p 0xeae5a9255320e61e314824418820c2),(2,p 0x2ea94a493447398314a1c318818c2)] ?_
  decide +kernel

theorem step11780 : Forces 15 137 12 [1,3,11,9,0,6,0,0,10,0,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step11781 : Forces 15 137 12 [1,3,0,9,11,6,0,0,10,0,0,8,5,2] [] Required := by
  refine priced 10004 [(500,p 0x75d39492ea94730939441c83c618830c2),(167,p 0x75d39492e992730839439c834618830c2),(250,p 0x3ab94a4954c839839ca24418820c2),(83,p 0xb5ac4210)] ?_
  decide +kernel

theorem step21761 : Forces 15 137 13 [1,3,0,9,0,6,11,0,10,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step21762 : Forces 15 137 13 [1,3,12,9,0,6,11,0,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step21763 : Forces 15 137 13 [1,3,0,9,12,6,11,0,10,0,0,8,5,2] [] Required := by
  refine priced 10000 [(175,p 0x3ae9ca497290714830941442083c718838c2),(351,p 0x3ae9ca4972907148309414420834618830c2),(527,p 0xeae5a9254941c420c24418820c2)] ?_
  decide +kernel

theorem step21764 : Forces 15 137 13 [1,3,0,9,0,6,11,12,10,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xeae5a9229481e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step36332 : Forces 15 137 15 [1,3,0,9,0,6,11,0,10,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step36333 : Forces 15 137 15 [1,3,14,9,0,6,11,0,10,12,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step36334 : Forces 15 137 15 [1,3,0,9,14,6,11,0,10,12,0,8,5,2] [] Required := by
  refine priced 10003 [(377,p 0x1d396a1cb497290714830941442083c618830c2),(378,p 0xe9cb50e5a4b94838a4184a0a34618830c2),(188,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step40886 : Forces 15 137 17 [1,3,0,9,0,6,11,14,10,12,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40887 : Forces 15 137 17 [1,3,16,9,0,6,11,14,10,12,0,8,5,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step40888 : Forces 15 137 17 [1,3,0,9,16,6,11,14,10,12,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step40889 : Forces 15 137 17 [1,3,0,9,0,6,11,14,10,12,16,8,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step39148 : Forces 15 137 16 [1,3,0,9,0,6,11,14,10,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step40886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40887⟩, True.intro⟩, step40888⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40889⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36335 : Forces 15 137 15 [1,3,0,9,0,6,11,14,10,12,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39148
  decide +kernel

theorem step36336 : Forces 15 137 15 [1,3,0,9,0,6,11,0,10,12,14,8,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step31057 : Forces 15 137 14 [1,3,0,9,0,6,11,0,10,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step36332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36333⟩, True.intro⟩, step36334⟩, True.intro⟩, True.intro⟩, step36335⟩, True.intro⟩, True.intro⟩, step36336⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21765 : Forces 15 137 13 [1,3,0,9,0,6,11,0,10,12,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31057
  decide +kernel

theorem step21766 : Forces 15 137 13 [1,3,0,9,0,6,11,0,10,0,12,8,5,2] [] Required := by
  refine priced 10003 [(556,p 0x1d2d492a4a0e25061e394824418820c2),(1111,p 0x192d49264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step11782 : Forces 15 137 12 [1,3,0,9,0,6,11,0,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step21761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21762⟩, True.intro⟩, step21763⟩, True.intro⟩, True.intro⟩, step21764⟩, True.intro⟩, step21765⟩, step21766⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21767 : Forces 15 137 13 [1,3,0,9,0,6,0,11,10,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e622394834518828c2),(2,p 0x7572d4914a41320e61e314824418820c2),(2,p 0xbaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step21768 : Forces 15 137 13 [1,3,12,9,0,6,0,11,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step21769 : Forces 15 137 13 [1,3,0,9,12,6,0,11,10,0,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step21770 : Forces 15 137 13 [1,3,0,9,0,6,12,11,10,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xeae5a9229481e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step36337 : Forces 15 137 15 [1,3,0,9,0,6,0,11,10,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step36338 : Forces 15 137 15 [1,3,14,9,0,6,0,11,10,12,0,8,5,2] [] Required := by
  refine priced 8 [(1,p 0xe98b51120e61a3148),(2,p 0x5ad63c7398314a)] ?_
  decide +kernel

theorem step36339 : Forces 15 137 15 [1,3,0,9,14,6,0,11,10,12,0,8,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1d396a1cb48b5a0a94730939441c834618830c2),(277,p 0xe9cb50c5a4a92730839439c834618830c2)] ?_
  decide +kernel

theorem step40890 : Forces 15 137 17 [1,3,0,9,0,6,14,11,10,12,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40891 : Forces 15 137 17 [1,3,16,9,0,6,14,11,10,12,0,8,5,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step40892 : Forces 15 137 17 [1,3,0,9,16,6,14,11,10,12,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step40893 : Forces 15 137 17 [1,3,0,9,0,6,14,11,10,12,16,8,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step39149 : Forces 15 137 16 [1,3,0,9,0,6,14,11,10,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step40890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40891⟩, True.intro⟩, step40892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40893⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36340 : Forces 15 137 15 [1,3,0,9,0,6,14,11,10,12,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39149
  decide +kernel

theorem step36341 : Forces 15 137 15 [1,3,0,9,0,6,0,11,10,12,14,8,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step31058 : Forces 15 137 14 [1,3,0,9,0,6,0,11,10,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step36337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36338⟩, True.intro⟩, step36339⟩, True.intro⟩, step36340⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36341⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21771 : Forces 15 137 13 [1,3,0,9,0,6,0,11,10,12,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31058
  decide +kernel

theorem step21772 : Forces 15 137 13 [1,3,0,9,0,6,0,11,10,0,12,8,5,2] [] Required := by
  refine priced 9998 [(217,p 0x1d394918a41528e626414834618830c2),(218,p 0x1d314916a41324e622394834518828c2),(217,p 0x192d4914a41320e61e314824418820c2),(652,p 0x172d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step11783 : Forces 15 137 12 [1,3,0,9,0,6,0,11,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step21767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21768⟩, True.intro⟩, step21769⟩, True.intro⟩, step21770⟩, True.intro⟩, True.intro⟩, step21771⟩, step21772⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21773 : Forces 15 137 13 [1,3,0,9,0,6,0,0,10,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25d524e622394834518828c2),(2,p 0x74b5a85ad255320e61e314824418820c2),(2,p 0x16b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step21774 : Forces 15 137 13 [1,3,12,9,0,6,0,0,10,11,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step21775 : Forces 15 137 13 [1,3,0,9,12,6,0,0,10,11,0,8,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step36342 : Forces 15 137 15 [1,3,0,9,0,6,12,0,10,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step36343 : Forces 15 137 15 [1,3,14,9,0,6,12,0,10,11,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step36344 : Forces 15 137 15 [1,3,0,9,14,6,12,0,10,11,0,8,5,2] [] Required := by
  refine priced 10003 [(377,p 0x1d396a1cb497290714830941442083c618830c2),(378,p 0xe9cb50e5a4b94838a4184a0a34618830c2),(188,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step40894 : Forces 15 137 17 [1,3,0,9,0,6,12,14,10,11,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40895 : Forces 15 137 17 [1,3,16,9,0,6,12,14,10,11,0,8,5,2] [] Required := by
  refine priced 5 [(1,p 0x1d2d6a1e3148)] ?_
  decide +kernel

theorem step42178 : Forces 15 137 18 [1,3,0,9,16,6,12,14,10,11,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42179 : Forces 15 137 18 [1,3,17,9,16,6,12,14,10,11,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step42180 : Forces 15 137 18 [1,3,0,9,16,6,12,14,10,11,17,8,5,2] [] Required := by
  refine collision 5 8 10 14 32 ?_
  decide +kernel

theorem step40896 : Forces 15 137 17 [1,3,0,9,16,6,12,14,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step42178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42179⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42180⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40897 : Forces 15 137 17 [1,3,0,9,0,6,12,14,10,11,16,8,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step39150 : Forces 15 137 16 [1,3,0,9,0,6,12,14,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step40894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40895⟩, True.intro⟩, step40896⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40897⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36345 : Forces 15 137 15 [1,3,0,9,0,6,12,14,10,11,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39150
  decide +kernel

theorem step36346 : Forces 15 137 15 [1,3,0,9,0,6,12,0,10,11,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step31059 : Forces 15 137 14 [1,3,0,9,0,6,12,0,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step36342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36343⟩, True.intro⟩, step36344⟩, True.intro⟩, True.intro⟩, step36345⟩, True.intro⟩, True.intro⟩, step36346⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21776 : Forces 15 137 13 [1,3,0,9,0,6,12,0,10,11,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31059
  decide +kernel

theorem step36347 : Forces 15 137 15 [1,3,0,9,0,6,0,12,10,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step36348 : Forces 15 137 15 [1,3,14,9,0,6,0,12,10,11,0,8,5,2] [] Required := by
  refine priced 8 [(1,p 0xe98b51120e61a3148),(2,p 0x5ad63c7398314a)] ?_
  decide +kernel

theorem step36349 : Forces 15 137 15 [1,3,0,9,14,6,0,12,10,11,0,8,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1d396a1cb48b5a0a94730939441c834618830c2),(277,p 0xe9cb50c5a4a92730839439c834618830c2)] ?_
  decide +kernel

theorem step40898 : Forces 15 137 17 [1,3,0,9,0,6,14,12,10,11,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40899 : Forces 15 137 17 [1,3,16,9,0,6,14,12,10,11,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step40900 : Forces 15 137 17 [1,3,0,9,16,6,14,12,10,11,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step40901 : Forces 15 137 17 [1,3,0,9,0,6,14,12,10,11,16,8,5,2] [] Required := by
  refine collision 5 9 9 14 42 ?_
  decide +kernel

theorem step39151 : Forces 15 137 16 [1,3,0,9,0,6,14,12,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step40898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40899⟩, True.intro⟩, step40900⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40901⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36350 : Forces 15 137 15 [1,3,0,9,0,6,14,12,10,11,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39151
  decide +kernel

theorem step36351 : Forces 15 137 15 [1,3,0,9,0,6,0,12,10,11,14,8,5,2] [] Required := by
  refine collision 7 9 10 12 22 ?_
  decide +kernel

theorem step31060 : Forces 15 137 14 [1,3,0,9,0,6,0,12,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step36347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36348⟩, True.intro⟩, step36349⟩, True.intro⟩, step36350⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36351⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21777 : Forces 15 137 13 [1,3,0,9,0,6,0,12,10,11,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31060
  decide +kernel

theorem step21778 : Forces 15 137 13 [1,3,0,9,0,6,0,0,10,11,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step11784 : Forces 15 137 12 [1,3,0,9,0,6,0,0,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step21773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21774⟩, True.intro⟩, step21775⟩, True.intro⟩, step21776⟩, step21777⟩, True.intro⟩, True.intro⟩, step21778⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11785 : Forces 15 137 12 [1,3,0,9,0,6,0,0,10,0,11,8,5,2] [] Required := by
  refine priced 9998 [(93,p 0x3a729265528e626414834618830c2),(277,p 0x3a72925d524e622414834618830c2),(93,p 0x3a629255324e61e394824418820c2),(833,p 0x2e5a9255320e61e314824418820c2)] ?_
  decide +kernel

theorem step5199 : Forces 15 137 11 [1,3,0,9,0,6,0,0,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step11779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11780⟩, True.intro⟩, step11781⟩, True.intro⟩, step11782⟩, step11783⟩, True.intro⟩, step11784⟩, step11785⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11786 : Forces 15 137 12 [1,3,0,9,0,6,0,0,0,10,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195d524e622394834518828c2),(2,p 0xe96b51755320e61e314824418820c2),(2,p 0x5ad6553447398314a1c318818c2)] ?_
  decide +kernel

theorem step11787 : Forces 15 137 12 [1,3,11,9,0,6,0,0,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step11788 : Forces 15 137 12 [1,3,0,9,11,6,0,0,0,10,0,8,5,2] [] Required := by
  refine priced 9995 [(312,p 0x74e5a8caea92730839441c834618830c2),(313,p 0x74e5a8caea92730839439c834518828c2),(312,p 0x74e5a8caaa92730839439c834518828c2),(313,p 0x94a439ce)] ?_
  decide +kernel

theorem step21779 : Forces 15 137 13 [1,3,0,9,0,6,11,0,0,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250622394834518828c2),(2,p 0x74b5a8baa4a0e21061e314824418820c2),(2,p 0x16b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step21780 : Forces 15 137 13 [1,3,12,9,0,6,11,0,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step21781 : Forces 15 137 13 [1,3,0,9,12,6,11,0,0,10,0,8,5,2] [] Required := by
  refine priced 10001 [(118,p 0x3a72d4757290714830941442083c718838c2),(235,p 0x3a72d4755290714830941442083c718838c2),(118,p 0x3a72d47552907148309414420834618830c2),(470,p 0x1d396a2ea948389418420a2c418820c2)] ?_
  decide +kernel

theorem step21782 : Forces 15 137 13 [1,3,0,9,0,6,11,12,0,10,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1d316a2a525025271e314824418820c2),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step36352 : Forces 15 137 15 [1,3,0,9,0,6,11,0,12,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step36353 : Forces 15 137 15 [1,3,14,9,0,6,11,0,12,10,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step36354 : Forces 15 137 15 [1,3,0,9,14,6,11,0,12,10,0,8,5,2] [] Required := by
  refine priced 10003 [(377,p 0x1d396a1cb497290714830941442083c618830c2),(378,p 0xe9cb50e5a4b94838a4184a0a34618830c2),(188,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step40902 : Forces 15 137 17 [1,3,0,9,0,6,11,14,12,10,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40903 : Forces 15 137 17 [1,3,16,9,0,6,11,14,12,10,0,8,5,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step40904 : Forces 15 137 17 [1,3,0,9,16,6,11,14,12,10,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step40905 : Forces 15 137 17 [1,3,0,9,0,6,11,14,12,10,16,8,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step39152 : Forces 15 137 16 [1,3,0,9,0,6,11,14,12,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step40902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40903⟩, True.intro⟩, step40904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40905⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36355 : Forces 15 137 15 [1,3,0,9,0,6,11,14,12,10,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39152
  decide +kernel

theorem step36356 : Forces 15 137 15 [1,3,0,9,0,6,11,0,12,10,14,8,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step31061 : Forces 15 137 14 [1,3,0,9,0,6,11,0,12,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step36352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36353⟩, True.intro⟩, step36354⟩, True.intro⟩, True.intro⟩, step36355⟩, True.intro⟩, True.intro⟩, step36356⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21783 : Forces 15 137 13 [1,3,0,9,0,6,11,0,12,10,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31061
  decide +kernel

theorem step21784 : Forces 15 137 13 [1,3,0,9,0,6,11,0,0,10,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xcae520e250622394834518828c2),(2,p 0xbaa4a0e21061e314824418820c2),(2,p 0x154c841c314a1c318818c2)] ?_
  decide +kernel

theorem step11789 : Forces 15 137 12 [1,3,0,9,0,6,11,0,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step21779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21780⟩, True.intro⟩, step21781⟩, True.intro⟩, True.intro⟩, step21782⟩, step21783⟩, True.intro⟩, step21784⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21785 : Forces 15 137 13 [1,3,0,9,0,6,0,11,0,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step21786 : Forces 15 137 13 [1,3,12,9,0,6,0,11,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step21787 : Forces 15 137 13 [1,3,0,9,12,6,0,11,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(172,p 0x3a72d474c4a0a94730939441c834618830c2),(345,p 0x3a72d464b4a0a94730939441c834618830c2),(173,p 0x3a72d464b4a0a92730839439c834618830c2),(172,p 0x3a72d464b4a0992730839439c834518828c2)] ?_
  decide +kernel

theorem step21788 : Forces 15 137 13 [1,3,0,9,0,6,12,11,0,10,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1d316a2a525025271e314824418820c2),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step36357 : Forces 15 137 15 [1,3,0,9,0,6,0,11,12,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step36358 : Forces 15 137 15 [1,3,14,9,0,6,0,11,12,10,0,8,5,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step36359 : Forces 15 137 15 [1,3,0,9,14,6,0,11,12,10,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step40906 : Forces 15 137 17 [1,3,0,9,0,6,14,11,12,10,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40907 : Forces 15 137 17 [1,3,16,9,0,6,14,11,12,10,0,8,5,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step40908 : Forces 15 137 17 [1,3,0,9,16,6,14,11,12,10,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step40909 : Forces 15 137 17 [1,3,0,9,0,6,14,11,12,10,16,8,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step39153 : Forces 15 137 16 [1,3,0,9,0,6,14,11,12,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step40906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40907⟩, True.intro⟩, step40908⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40909⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36360 : Forces 15 137 15 [1,3,0,9,0,6,14,11,12,10,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39153
  decide +kernel

theorem step36361 : Forces 15 137 15 [1,3,0,9,0,6,0,11,12,10,14,8,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step31062 : Forces 15 137 14 [1,3,0,9,0,6,0,11,12,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step36357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36358⟩, True.intro⟩, step36359⟩, True.intro⟩, step36360⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36361⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21789 : Forces 15 137 13 [1,3,0,9,0,6,0,11,12,10,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31062
  decide +kernel

theorem step21790 : Forces 15 137 13 [1,3,0,9,0,6,0,11,0,10,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step11790 : Forces 15 137 12 [1,3,0,9,0,6,0,11,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step21785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21786⟩, True.intro⟩, step21787⟩, True.intro⟩, step21788⟩, True.intro⟩, step21789⟩, True.intro⟩, step21790⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21791 : Forces 15 137 13 [1,3,0,9,0,6,0,0,11,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25d524e622394834518828c2),(2,p 0x74b5a85ad255320e61e314824418820c2),(2,p 0x16b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step21792 : Forces 15 137 13 [1,3,12,9,0,6,0,0,11,10,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step21793 : Forces 15 137 13 [1,3,0,9,12,6,0,0,11,10,0,8,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step36362 : Forces 15 137 15 [1,3,0,9,0,6,12,0,11,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step36363 : Forces 15 137 15 [1,3,14,9,0,6,12,0,11,10,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step36364 : Forces 15 137 15 [1,3,0,9,14,6,12,0,11,10,0,8,5,2] [] Required := by
  refine priced 10003 [(377,p 0x1d396a1cb497290714830941442083c618830c2),(378,p 0xe9cb50e5a4b94838a4184a0a34618830c2),(188,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step40910 : Forces 15 137 17 [1,3,0,9,0,6,12,14,11,10,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40911 : Forces 15 137 17 [1,3,16,9,0,6,12,14,11,10,0,8,5,2] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step40912 : Forces 15 137 17 [1,3,0,9,16,6,12,14,11,10,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step40913 : Forces 15 137 17 [1,3,0,9,0,6,12,14,11,10,16,8,5,2] [] Required := by
  refine collision 6 8 9 11 26 ?_
  decide +kernel

theorem step39154 : Forces 15 137 16 [1,3,0,9,0,6,12,14,11,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step40910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40911⟩, True.intro⟩, step40912⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40913⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36365 : Forces 15 137 15 [1,3,0,9,0,6,12,14,11,10,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39154
  decide +kernel

theorem step36366 : Forces 15 137 15 [1,3,0,9,0,6,12,0,11,10,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step31063 : Forces 15 137 14 [1,3,0,9,0,6,12,0,11,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step36362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36363⟩, True.intro⟩, step36364⟩, True.intro⟩, True.intro⟩, step36365⟩, True.intro⟩, True.intro⟩, step36366⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21794 : Forces 15 137 13 [1,3,0,9,0,6,12,0,11,10,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31063
  decide +kernel

theorem step36367 : Forces 15 137 15 [1,3,0,9,0,6,0,12,11,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step36368 : Forces 15 137 15 [1,3,14,9,0,6,0,12,11,10,0,8,5,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step36369 : Forces 15 137 15 [1,3,0,9,14,6,0,12,11,10,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step40914 : Forces 15 137 17 [1,3,0,9,0,6,14,12,11,10,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40915 : Forces 15 137 17 [1,3,16,9,0,6,14,12,11,10,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step42181 : Forces 15 137 18 [1,3,0,9,16,6,14,12,11,10,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42182 : Forces 15 137 18 [1,3,17,9,16,6,14,12,11,10,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step42183 : Forces 15 137 18 [1,3,0,9,16,6,14,12,11,10,17,8,5,2] [] Required := by
  refine collision 5 8 10 14 32 ?_
  decide +kernel

theorem step40916 : Forces 15 137 17 [1,3,0,9,16,6,14,12,11,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step42181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42183⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40917 : Forces 15 137 17 [1,3,0,9,0,6,14,12,11,10,16,8,5,2] [] Required := by
  refine collision 6 8 9 11 26 ?_
  decide +kernel

theorem step39155 : Forces 15 137 16 [1,3,0,9,0,6,14,12,11,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step40914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40915⟩, True.intro⟩, step40916⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40917⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36370 : Forces 15 137 15 [1,3,0,9,0,6,14,12,11,10,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39155
  decide +kernel

theorem step36371 : Forces 15 137 15 [1,3,0,9,0,6,0,12,11,10,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step31064 : Forces 15 137 14 [1,3,0,9,0,6,0,12,11,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step36367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36368⟩, True.intro⟩, step36369⟩, True.intro⟩, step36370⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36371⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21795 : Forces 15 137 13 [1,3,0,9,0,6,0,12,11,10,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31064
  decide +kernel

theorem step21796 : Forces 15 137 13 [1,3,0,9,0,6,0,0,11,10,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step11791 : Forces 15 137 12 [1,3,0,9,0,6,0,0,11,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step21791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21792⟩, True.intro⟩, step21793⟩, True.intro⟩, step21794⟩, step21795⟩, True.intro⟩, True.intro⟩, step21796⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11792 : Forces 15 137 12 [1,3,0,9,0,6,0,0,0,10,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x195d524e622394834518828c2),(2,p 0x1755320e61e314824418820c2),(2,p 0x553447398314a1c318818c2)] ?_
  decide +kernel

theorem step5200 : Forces 15 137 11 [1,3,0,9,0,6,0,0,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step11786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11787⟩, True.intro⟩, step11788⟩, True.intro⟩, step11789⟩, step11790⟩, step11791⟩, True.intro⟩, step11792⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5201 : Forces 15 137 11 [1,3,0,9,0,6,0,0,0,0,10,8,5,2] [] Required := by
  refine priced 10000 [(556,p 0x6d755320e61e314824418820c2),(555,p 0x5d755320e61e314824418820c2),(1111,p 0x5d54d11ce61a31481c318818c2)] ?_
  decide +kernel

theorem step2366 : Forces 15 137 10 [1,3,0,9,0,6,0,0,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step5194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5195⟩, True.intro⟩, step5196⟩, True.intro⟩, step5197⟩, step5198⟩, step5199⟩, step5200⟩, step5201⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2367 : Forces 15 137 10 [1,3,0,0,9,6,0,0,0,0,0,8,5,2] [] Required := by
  refine collision 4 6 11 14 15 ?_
  decide +kernel

theorem step2368 : Forces 15 137 10 [1,3,0,0,0,6,9,0,0,0,0,8,5,2] [] Required := by
  refine collision 5 7 11 14 15 ?_
  decide +kernel

end Pure15L137
