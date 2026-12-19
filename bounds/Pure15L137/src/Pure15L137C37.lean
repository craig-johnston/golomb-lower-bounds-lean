import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step1989 : Forces 15 137 10 [1,3,0,7,0,0,0,0,5,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x75d74c524baa9a2394834518828c2),(2,p 0x75d5cb524aa689e314824418820c2),(2,p 0x1d5d529492689e314a1c318818c2)] ?_
  decide +kernel

theorem step1990 : Forces 15 137 10 [1,3,9,7,0,0,0,0,5,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62925d54d11ca40c51852882942),(2,p 0x75d5cb524aa689e3148),(2,p 0x1d5d529492689e314a)] ?_
  decide +kernel

theorem step1991 : Forces 15 137 10 [1,3,0,7,9,0,0,0,5,0,0,0,6,2] [] Required := by
  refine priced 10001 [(49,p 0x3aeba62925d54c9314418834618830c2),(728,p 0x3aeba62925d54c8314398834518828c2),(48,p 0x3aeb25a925554c8314398834518828c2),(97,p 0x3aeb25a925554c831439882c518828c2),(49,p 0x3aeb25a925534c831439882c518828c2),(48,p 0x3acaa52925533c631431882c418820c2),(49,p 0xe63089e318c)] ?_
  decide +kernel

theorem step3949 : Forces 15 137 11 [1,3,0,7,0,9,0,0,5,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925d524e622394834518828c2),(2,p 0x3aeae5a9255320e61e314824418820c2),(2,p 0xeaea94a493447398314a1c318818c2)] ?_
  decide +kernel

theorem step3950 : Forces 15 137 11 [1,3,10,7,0,9,0,0,5,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1d75d31492ea9273111ca40c51852882942),(2,p 0x3aeae5a9255320e61e3148),(2,p 0xeaea94a493447398314a)] ?_
  decide +kernel

theorem step3951 : Forces 15 137 11 [1,3,0,7,10,9,0,0,5,0,0,0,6,2] [] Required := by
  refine priced 10001 [(115,p 0x1d75d39492ea94730939449c83c718838c2),(46,p 0x1d75d31492ea92730839439c834618830c2),(665,p 0x1d75d31492ea92730839439c834518828c2),(46,p 0x1d7572d492a992730839439c834518828c2),(22,p 0x1d7572d492a992730839439c82c518828c2),(46,p 0x1d7572d492a990730739439c82c518828c2)] ?_
  decide +kernel

theorem step3952 : Forces 15 137 11 [1,3,0,7,0,9,10,0,5,0,0,0,6,2] [] Required := by
  refine priced 10000 [(351,p 0x1d75d39492e520e290626394834618830c2),(175,p 0x1d7592d492a520e25061e39482c518828c2),(176,p 0x1d7572d492a4a0e25061e314824418820c2),(526,p 0x1d7572d492a4a0e21061e314824418820c2),(351,p 0xc6305294)] ?_
  decide +kernel

theorem step3953 : Forces 15 137 11 [1,3,0,7,0,9,0,10,5,0,0,0,6,2] [] Required := by
  refine priced 49 [(2,p 0x1d75d394918a41528e626414834618830c2),(3,p 0x1d7572d4914a41320e61e314824418820c2),(1,p 0x1d657294914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step3954 : Forces 15 137 11 [1,3,0,7,0,9,0,0,5,10,0,0,6,2] [] Required := by
  refine priced 10002 [(614,p 0x1d74e5a872d25d528e622394834618830c2),(175,p 0x1d74c5a85ad255524e61e314824418820c2),(176,p 0xeb25ad455320e61e314824418820c2),(88,p 0xeb25ad455120e61a294824418820c2),(351,p 0x318c2239ce)] ?_
  decide +kernel

theorem step3955 : Forces 15 137 11 [1,3,0,7,0,9,0,0,5,0,10,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b3a62925d524e622394834518828c2),(1,p 0x1d398b2e5a9255320e61e314824418820c2)] ?_
  decide +kernel

theorem step8852 : Forces 15 137 12 [1,3,0,7,0,9,0,0,5,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925d524e622394834518828c2),(2,p 0xeae5a9255320e61e314824418820c2),(2,p 0x2ea94a493447398314a1c318818c2)] ?_
  decide +kernel

theorem step8853 : Forces 15 137 12 [1,3,11,7,0,9,0,0,5,0,0,10,6,2] [] Required := by
  refine collision 2 4 11 14 18 ?_
  decide +kernel

theorem step8854 : Forces 15 137 12 [1,3,0,7,11,9,0,0,5,0,0,10,6,2] [] Required := by
  refine collision 3 5 11 14 18 ?_
  decide +kernel

theorem step17759 : Forces 15 137 13 [1,3,0,7,0,9,11,0,5,0,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step17760 : Forces 15 137 13 [1,3,12,7,0,9,11,0,5,0,0,10,6,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step17761 : Forces 15 137 13 [1,3,0,7,12,9,11,0,5,0,0,10,6,2] [] Required := by
  refine priced 10000 [(526,p 0x3ae9ca497290714830941442083c618830c2),(527,p 0xeae5a9254941c420c24418820c2)] ?_
  decide +kernel

theorem step17762 : Forces 15 137 13 [1,3,0,7,0,9,11,12,5,0,0,10,6,2] [] Required := by
  refine priced 7 [(1,p 0x1d64b524529029471e39482c418820c2)] ?_
  decide +kernel

theorem step28730 : Forces 15 137 14 [1,3,0,7,0,9,11,0,5,12,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step28731 : Forces 15 137 14 [1,3,13,7,0,9,11,0,5,12,0,10,6,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step28732 : Forces 15 137 14 [1,3,0,7,13,9,11,0,5,12,0,10,6,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step28733 : Forces 15 137 14 [1,3,0,7,0,9,11,13,5,12,0,10,6,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step28734 : Forces 15 137 14 [1,3,0,7,0,9,11,0,5,12,13,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step17763 : Forces 15 137 13 [1,3,0,7,0,9,11,0,5,12,0,10,6,2] [] Required := by
  refine splitGap ?_ step28730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28731⟩, True.intro⟩, step28732⟩, True.intro⟩, True.intro⟩, step28733⟩, True.intro⟩, True.intro⟩, step28734⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17764 : Forces 15 137 13 [1,3,0,7,0,9,11,0,5,0,12,10,6,2] [] Required := by
  refine priced 16 [(1,p 0x1d31492e520e250622394834518828c2),(1,p 0x172d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step8855 : Forces 15 137 12 [1,3,0,7,0,9,11,0,5,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step17759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17760⟩, True.intro⟩, step17761⟩, True.intro⟩, True.intro⟩, step17762⟩, True.intro⟩, step17763⟩, step17764⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8856 : Forces 15 137 12 [1,3,0,7,0,9,0,11,5,0,0,10,6,2] [] Required := by
  refine collision 7 9 11 13 16 ?_
  decide +kernel

theorem step8857 : Forces 15 137 12 [1,3,0,7,0,9,0,0,5,11,0,10,6,2] [] Required := by
  refine collision 8 10 11 13 16 ?_
  decide +kernel

theorem step8858 : Forces 15 137 12 [1,3,0,7,0,9,0,0,5,0,11,10,6,2] [] Required := by
  refine priced 16 [(1,p 0x3a62925d524e622394834518828c2),(1,p 0x2e5a9255320e61e314824418820c2)] ?_
  decide +kernel

theorem step3956 : Forces 15 137 11 [1,3,0,7,0,9,0,0,5,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step8852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8853⟩, True.intro⟩, step8854⟩, True.intro⟩, step8855⟩, step8856⟩, True.intro⟩, step8857⟩, step8858⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1992 : Forces 15 137 10 [1,3,0,7,0,9,0,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step3949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3950⟩, True.intro⟩, step3951⟩, True.intro⟩, step3952⟩, step3953⟩, True.intro⟩, step3954⟩, step3955⟩, step3956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3957 : Forces 15 137 11 [1,3,0,7,0,0,9,0,5,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c9a2394834518828c2),(2,p 0x3aeae5a9254941c89e314824418820c2),(2,p 0xeaea94a49321071e314a1c318818c2)] ?_
  decide +kernel

theorem step3958 : Forces 15 137 11 [1,3,10,7,0,0,9,0,5,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e4d11ca40c51852882942),(2,p 0x3aeae5a9254941c89e3148),(2,p 0xeaea94a49321071e314a)] ?_
  decide +kernel

theorem step3959 : Forces 15 137 11 [1,3,0,7,10,0,9,0,5,0,0,0,6,2] [] Required := by
  refine priced 10003 [(769,p 0x1d75d31492e520e4c8314398834518828c2),(257,p 0x1d7572d492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step8859 : Forces 15 137 12 [1,3,0,7,0,10,9,0,5,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e250622394834518828c2),(2,p 0x1d7572d492a4a0e21061e314824418820c2),(2,p 0x3abaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step8860 : Forces 15 137 12 [1,3,11,7,0,10,9,0,5,0,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0xeaeb94a49321071a2948)] ?_
  decide +kernel

theorem step8861 : Forces 15 137 12 [1,3,0,7,11,10,9,0,5,0,0,0,6,2] [] Required := by
  refine priced 10005 [(400,p 0xebae9ca4992d0714830a4144a083c718838c2),(267,p 0xebae9aa495290714830941442083c718838c2)] ?_
  decide +kernel

theorem step8862 : Forces 15 137 12 [1,3,0,7,0,10,9,11,5,0,0,0,6,2] [] Required := by
  refine priced 10002 [(196,p 0xebae9ca48c5205a8e29462a51483c718838c2),(1177,p 0x3aeae5a9229481e314824418820c2)] ?_
  decide +kernel

theorem step8863 : Forces 15 137 12 [1,3,0,7,0,10,9,0,5,11,0,0,6,2] [] Required := by
  refine priced 9999 [(370,p 0xeba72d439692e520e290622394834618830c2),(186,p 0xeba62d42d692a520e25061e39482c518828c2),(185,p 0xeba62d42d692a520e25061e39482c418820c2),(370,p 0xeba62d42d692a520e25061e31482c418820c2)] ?_
  decide +kernel

theorem step8864 : Forces 15 137 12 [1,3,0,7,0,10,9,0,5,0,11,0,6,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d31492e520e250622394834518828c2),(1,p 0xe9cc5972d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step8865 : Forces 15 137 12 [1,3,0,7,0,10,9,0,5,0,0,11,6,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step3960 : Forces 15 137 11 [1,3,0,7,0,10,9,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step8859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8860⟩, True.intro⟩, step8861⟩, True.intro⟩, True.intro⟩, step8862⟩, True.intro⟩, step8863⟩, step8864⟩, step8865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3961 : Forces 15 137 11 [1,3,0,7,0,0,9,10,5,0,0,0,6,2] [] Required := by
  refine priced 10000 [(573,p 0x1d75b314916a40a51c9a239482c518828c2),(52,p 0x1d7592d4914a40a51c9a239482c518828c2),(156,p 0x1d7592d4914a40a51c99e31482c518828c2),(52,p 0x1d7572d4914a40a51c99e31482c518828c2),(417,p 0x1d7572d4914a40a51c99e314824418820c2)] ?_
  decide +kernel

theorem step3962 : Forces 15 137 11 [1,3,0,7,0,0,9,0,5,10,0,0,6,2] [] Required := by
  refine priced 10002 [(286,p 0x1d74e5a86ad25ca41caa2394834518828c2),(285,p 0x1d74d5a862d254a41c99e39482c518828c2),(286,p 0x1d74c5a85ad254a41c99e39482c518828c2),(286,p 0x1d74c5a85ad254a41c99e31482c418820c2),(286,p 0xc630318c)] ?_
  decide +kernel

theorem step3963 : Forces 15 137 11 [1,3,0,7,0,0,9,0,5,0,10,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b3a62925ca41c9a2394834518828c2),(1,p 0x1d398b2e5a9254941c89e314824418820c2)] ?_
  decide +kernel

theorem step8866 : Forces 15 137 12 [1,3,0,7,0,0,9,0,5,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c9a2394834518828c2),(2,p 0xeae5a9254941c89e314824418820c2),(2,p 0x2ea94a49321071e314a1c318818c2)] ?_
  decide +kernel

theorem step8867 : Forces 15 137 12 [1,3,11,7,0,0,9,0,5,0,0,10,6,2] [] Required := by
  refine collision 2 4 11 14 18 ?_
  decide +kernel

theorem step8868 : Forces 15 137 12 [1,3,0,7,11,0,9,0,5,0,0,10,6,2] [] Required := by
  refine collision 3 5 11 14 18 ?_
  decide +kernel

theorem step17765 : Forces 15 137 13 [1,3,0,7,0,11,9,0,5,0,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step17766 : Forces 15 137 13 [1,3,12,7,0,11,9,0,5,0,0,10,6,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step17767 : Forces 15 137 13 [1,3,0,7,12,11,9,0,5,0,0,10,6,2] [] Required := by
  refine priced 9 [(1,p 0x1d6cc524a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step17768 : Forces 15 137 13 [1,3,0,7,0,11,9,12,5,0,0,10,6,2] [] Required := by
  refine priced 7 [(1,p 0x1d64b524529029471e39482c418820c2)] ?_
  decide +kernel

theorem step28735 : Forces 15 137 14 [1,3,0,7,0,11,9,0,5,12,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step28736 : Forces 15 137 14 [1,3,13,7,0,11,9,0,5,12,0,10,6,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step28737 : Forces 15 137 14 [1,3,0,7,13,11,9,0,5,12,0,10,6,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step28738 : Forces 15 137 14 [1,3,0,7,0,11,9,13,5,12,0,10,6,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step28739 : Forces 15 137 14 [1,3,0,7,0,11,9,0,5,12,13,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step17769 : Forces 15 137 13 [1,3,0,7,0,11,9,0,5,12,0,10,6,2] [] Required := by
  refine splitGap ?_ step28735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28736⟩, True.intro⟩, step28737⟩, True.intro⟩, True.intro⟩, step28738⟩, True.intro⟩, True.intro⟩, step28739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17770 : Forces 15 137 13 [1,3,0,7,0,11,9,0,5,0,12,10,6,2] [] Required := by
  refine priced 16 [(1,p 0x1d31492e520e250622394834518828c2),(1,p 0x172d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step8869 : Forces 15 137 12 [1,3,0,7,0,11,9,0,5,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step17765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17766⟩, True.intro⟩, step17767⟩, True.intro⟩, True.intro⟩, step17768⟩, True.intro⟩, step17769⟩, step17770⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8870 : Forces 15 137 12 [1,3,0,7,0,0,9,11,5,0,0,10,6,2] [] Required := by
  refine collision 7 9 11 13 16 ?_
  decide +kernel

theorem step8871 : Forces 15 137 12 [1,3,0,7,0,0,9,0,5,11,0,10,6,2] [] Required := by
  refine collision 8 10 11 13 16 ?_
  decide +kernel

theorem step8872 : Forces 15 137 12 [1,3,0,7,0,0,9,0,5,0,11,10,6,2] [] Required := by
  refine priced 10002 [(408,p 0x3a6a925ca41c9a239482c518828c2),(204,p 0x325a9254941c89e39482c418820c2),(612,p 0x2e5a9254941c89e314824418820c2),(205,p 0x2e5a924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step3964 : Forces 15 137 11 [1,3,0,7,0,0,9,0,5,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step8866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8867⟩, True.intro⟩, step8868⟩, step8869⟩, True.intro⟩, step8870⟩, True.intro⟩, step8871⟩, step8872⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1993 : Forces 15 137 10 [1,3,0,7,0,0,9,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step3957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3958⟩, True.intro⟩, step3959⟩, step3960⟩, True.intro⟩, step3961⟩, True.intro⟩, step3962⟩, step3963⟩, step3964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1994 : Forces 15 137 10 [1,3,0,7,0,0,0,9,5,0,0,0,6,2] [] Required := by
  refine priced 9999 [(370,p 0x3aeba729231482eaa6414834618830c2),(371,p 0x3aeb25a9229482a99e31482c518828c2),(370,p 0x3aeae529229482689a314824418820c2)] ?_
  decide +kernel

theorem step1995 : Forces 15 137 10 [1,3,0,7,0,0,0,0,5,9,0,0,6,2] [] Required := by
  refine priced 10003 [(278,p 0x3ae9cb50e5a4baaaa6414834618830c2),(278,p 0x3ae9cb50e5a4baaaa2394834518828c2),(185,p 0x3ae9ab50c5a4aaa99e39482c518828c2),(370,p 0x1d64b5a8aa679a294824418820c2),(185,p 0x318c1e318c)] ?_
  decide +kernel

theorem step1996 : Forces 15 137 10 [1,3,0,7,0,0,0,0,5,0,9,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x3a731674c524baa9a2394834518828c2),(1,p 0x3a73165cb524aa689e314824418820c2)] ?_
  decide +kernel

theorem step3965 : Forces 15 137 11 [1,3,0,7,0,0,0,0,5,0,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x1d74c524baa9a2394834518828c2),(2,p 0x1d5cb524aa689e314824418820c2),(2,p 0x5d529492689e314a1c318818c2)] ?_
  decide +kernel

theorem step3966 : Forces 15 137 11 [1,3,10,7,0,0,0,0,5,0,0,9,6,2] [] Required := by
  refine collision 2 4 11 14 17 ?_
  decide +kernel

theorem step3967 : Forces 15 137 11 [1,3,0,7,10,0,0,0,5,0,0,9,6,2] [] Required := by
  refine collision 3 5 11 14 17 ?_
  decide +kernel

theorem step8873 : Forces 15 137 12 [1,3,0,7,0,10,0,0,5,0,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925d524e622394834518828c2),(2,p 0xeae5a9255320e61e314824418820c2),(2,p 0x2ea94a493447398314a1c318818c2)] ?_
  decide +kernel

theorem step8874 : Forces 15 137 12 [1,3,11,7,0,10,0,0,5,0,0,9,6,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step8875 : Forces 15 137 12 [1,3,0,7,11,10,0,0,5,0,0,9,6,2] [] Required := by
  refine priced 10000 [(192,p 0x75d394932a94730939449c83c618830c2),(193,p 0x75d394932a92730939441c834618830c2),(192,p 0x75d39492ea92730939441c834618830c2),(288,p 0x7592d492a992730739439c82c518828c2),(97,p 0x1754a52499e39cc1c318818c2)] ?_
  decide +kernel

theorem step17771 : Forces 15 137 13 [1,3,0,7,0,10,11,0,5,0,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step17772 : Forces 15 137 13 [1,3,12,7,0,10,11,0,5,0,0,9,6,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step17773 : Forces 15 137 13 [1,3,0,7,12,10,11,0,5,0,0,9,6,2] [] Required := by
  refine priced 10000 [(526,p 0x3ae9ca497290714830941442083c618830c2),(527,p 0xeae5a9254941c420c24418820c2)] ?_
  decide +kernel

theorem step17774 : Forces 15 137 13 [1,3,0,7,0,10,11,12,5,0,0,9,6,2] [] Required := by
  refine collision 7 9 11 14 17 ?_
  decide +kernel

theorem step17775 : Forces 15 137 13 [1,3,0,7,0,10,11,0,5,12,0,9,6,2] [] Required := by
  refine collision 8 10 11 14 17 ?_
  decide +kernel

theorem step17776 : Forces 15 137 13 [1,3,0,7,0,10,11,0,5,0,12,9,6,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step8876 : Forces 15 137 12 [1,3,0,7,0,10,11,0,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step17771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17772⟩, True.intro⟩, step17773⟩, True.intro⟩, True.intro⟩, step17774⟩, True.intro⟩, step17775⟩, step17776⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8877 : Forces 15 137 12 [1,3,0,7,0,10,0,11,5,0,0,9,6,2] [] Required := by
  refine priced 10004 [(467,p 0x75d394918a41528e626414834618830c2),(666,p 0x757294914a41320e61a314824418820c2),(67,p 0x655294914a41320e61a314824418820c2),(67,p 0xa94a48739c294a)] ?_
  decide +kernel

theorem step17777 : Forces 15 137 13 [1,3,0,7,0,10,0,0,5,11,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25d524e622394834518828c2),(2,p 0x74b5a85ad255320e61e314824418820c2),(2,p 0x16b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step17778 : Forces 15 137 13 [1,3,12,7,0,10,0,0,5,11,0,9,6,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step17779 : Forces 15 137 13 [1,3,0,7,12,10,0,0,5,11,0,9,6,2] [] Required := by
  refine priced 102 [(7,p 0x3a72d439692ea94730939441c834618830c2),(1,p 0x3a72d431692aa92730739439c834618830c2),(1,p 0xb5ac99e39cc24418820c2)] ?_
  decide +kernel

theorem step28740 : Forces 15 137 14 [1,3,0,7,0,10,12,0,5,11,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step28741 : Forces 15 137 14 [1,3,13,7,0,10,12,0,5,11,0,9,6,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step28742 : Forces 15 137 14 [1,3,0,7,13,10,12,0,5,11,0,9,6,2] [] Required := by
  refine priced 28 [(1,p 0x1d396a1cb4972907148309414420834618830c2),(1,p 0x74c5a862d254a41c4a0c2c518828c2),(1,p 0x74c5a85ad254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step35410 : Forces 15 137 15 [1,3,0,7,0,10,12,13,5,11,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35411 : Forces 15 137 15 [1,3,14,7,0,10,12,13,5,11,0,9,6,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step35412 : Forces 15 137 15 [1,3,0,7,14,10,12,13,5,11,0,9,6,2] [] Required := by
  refine priced 51 [(3,p 0xe9cb50d5a462d034618830c2),(1,p 0xe9cb50c5a45ad034618830c2),(1,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step35413 : Forces 15 137 15 [1,3,0,7,0,10,12,13,5,11,14,9,6,2] [] Required := by
  refine collision 7 10 10 13 29 ?_
  decide +kernel

theorem step28743 : Forces 15 137 14 [1,3,0,7,0,10,12,13,5,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step35410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35411⟩, True.intro⟩, step35412⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35413⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28744 : Forces 15 137 14 [1,3,0,7,0,10,12,0,5,11,13,9,6,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step17780 : Forces 15 137 13 [1,3,0,7,0,10,12,0,5,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step28740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28741⟩, True.intro⟩, step28742⟩, True.intro⟩, True.intro⟩, step28743⟩, True.intro⟩, True.intro⟩, step28744⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17781 : Forces 15 137 13 [1,3,0,7,0,10,0,12,5,11,0,9,6,2] [] Required := by
  refine collision 7 9 11 14 17 ?_
  decide +kernel

theorem step17782 : Forces 15 137 13 [1,3,0,7,0,10,0,0,5,11,12,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step8878 : Forces 15 137 12 [1,3,0,7,0,10,0,0,5,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step17777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17778⟩, True.intro⟩, step17779⟩, True.intro⟩, step17780⟩, step17781⟩, True.intro⟩, True.intro⟩, step17782⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8879 : Forces 15 137 12 [1,3,0,7,0,10,0,0,5,0,11,9,6,2] [] Required := by
  refine priced 16 [(1,p 0x3a62925d524e622394834518828c2),(1,p 0x2e5a9255320e61e314824418820c2)] ?_
  decide +kernel

theorem step3968 : Forces 15 137 11 [1,3,0,7,0,10,0,0,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step8873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8874⟩, True.intro⟩, step8875⟩, True.intro⟩, step8876⟩, step8877⟩, True.intro⟩, step8878⟩, step8879⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8880 : Forces 15 137 12 [1,3,0,7,0,0,10,0,5,0,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c9a2394834518828c2),(2,p 0xeae5a9254941c89e314824418820c2),(2,p 0x2ea94a49321071e314a1c318818c2)] ?_
  decide +kernel

theorem step8881 : Forces 15 137 12 [1,3,11,7,0,0,10,0,5,0,0,9,6,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step8882 : Forces 15 137 12 [1,3,0,7,11,0,10,0,5,0,0,9,6,2] [] Required := by
  refine priced 28 [(1,p 0x75d31492e520e4c9314398834518828c2),(1,p 0x75d31492a520e4c831439882c518828c2),(1,p 0x7592d492a520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step17783 : Forces 15 137 13 [1,3,0,7,0,11,10,0,5,0,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step17784 : Forces 15 137 13 [1,3,12,7,0,11,10,0,5,0,0,9,6,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step17785 : Forces 15 137 13 [1,3,0,7,12,11,10,0,5,0,0,9,6,2] [] Required := by
  refine priced 9 [(1,p 0x1d6cc524a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step17786 : Forces 15 137 13 [1,3,0,7,0,11,10,12,5,0,0,9,6,2] [] Required := by
  refine collision 7 9 11 14 17 ?_
  decide +kernel

theorem step17787 : Forces 15 137 13 [1,3,0,7,0,11,10,0,5,12,0,9,6,2] [] Required := by
  refine collision 8 10 11 14 17 ?_
  decide +kernel

theorem step17788 : Forces 15 137 13 [1,3,0,7,0,11,10,0,5,0,12,9,6,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step8883 : Forces 15 137 12 [1,3,0,7,0,11,10,0,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step17783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17784⟩, True.intro⟩, step17785⟩, True.intro⟩, True.intro⟩, step17786⟩, True.intro⟩, step17787⟩, step17788⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17789 : Forces 15 137 13 [1,3,0,7,0,0,10,11,5,0,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a40a51c9a2394834518828c2),(2,p 0x3ab96a48a52089e314824418820c2),(2,p 0x5d529491e314a1c318818c2)] ?_
  decide +kernel

theorem step17790 : Forces 15 137 13 [1,3,12,7,0,0,10,11,5,0,0,9,6,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step17791 : Forces 15 137 13 [1,3,0,7,12,0,10,11,5,0,0,9,6,2] [] Required := by
  refine priced 10002 [(131,p 0x3ae9ca48c5205a8e549314498834618830c2),(327,p 0x3ae98a48b520528e4c831439882c518828c2),(522,p 0x3ac96a48a520528e4c731439882c518828c2),(131,p 0x1d5cb5245290447314318824418820c2)] ?_
  decide +kernel

theorem step17792 : Forces 15 137 13 [1,3,0,7,0,12,10,11,5,0,0,9,6,2] [] Required := by
  refine priced 7 [(1,p 0x1d64b524529029471e39482c418820c2)] ?_
  decide +kernel

theorem step17793 : Forces 15 137 13 [1,3,0,7,0,0,10,11,5,12,0,9,6,2] [] Required := by
  refine collision 8 10 11 14 17 ?_
  decide +kernel

theorem step17794 : Forces 15 137 13 [1,3,0,7,0,0,10,11,5,0,12,9,6,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step8884 : Forces 15 137 12 [1,3,0,7,0,0,10,11,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step17789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17790⟩, True.intro⟩, step17791⟩, step17792⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17793⟩, step17794⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17795 : Forces 15 137 13 [1,3,0,7,0,0,10,0,5,11,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c9a2394834518828c2),(2,p 0x74b5a85ad254941c89e314824418820c2),(2,p 0x16b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step17796 : Forces 15 137 13 [1,3,12,7,0,0,10,0,5,11,0,9,6,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step17797 : Forces 15 137 13 [1,3,0,7,12,0,10,0,5,11,0,9,6,2] [] Required := by
  refine priced 9997 [(112,p 0x3a72d439692e520e549314418834618830c2),(562,p 0x3a72d431692e520e4c8314398834518828c2),(337,p 0x3a62d42d692a520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step28745 : Forces 15 137 14 [1,3,0,7,0,12,10,0,5,11,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step28746 : Forces 15 137 14 [1,3,13,7,0,12,10,0,5,11,0,9,6,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step28747 : Forces 15 137 14 [1,3,0,7,13,12,10,0,5,11,0,9,6,2] [] Required := by
  refine priced 28 [(1,p 0x1d396a1cb4972907148309414420834618830c2),(1,p 0x74c5a862d254a41c4a0c2c518828c2),(1,p 0x74c5a85ad254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step35414 : Forces 15 137 15 [1,3,0,7,0,12,10,13,5,11,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35415 : Forces 15 137 15 [1,3,14,7,0,12,10,13,5,11,0,9,6,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step35416 : Forces 15 137 15 [1,3,0,7,14,12,10,13,5,11,0,9,6,2] [] Required := by
  refine priced 51 [(2,p 0xe9cb50e5a45ad034618830c2),(2,p 0xe9cb50d5a45ad034618830c2),(1,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step35417 : Forces 15 137 15 [1,3,0,7,0,12,10,13,5,11,14,9,6,2] [] Required := by
  refine collision 7 10 10 13 29 ?_
  decide +kernel

theorem step28748 : Forces 15 137 14 [1,3,0,7,0,12,10,13,5,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step35414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35415⟩, True.intro⟩, step35416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35417⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28749 : Forces 15 137 14 [1,3,0,7,0,12,10,0,5,11,13,9,6,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step17798 : Forces 15 137 13 [1,3,0,7,0,12,10,0,5,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step28745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28746⟩, True.intro⟩, step28747⟩, True.intro⟩, True.intro⟩, step28748⟩, True.intro⟩, True.intro⟩, step28749⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17799 : Forces 15 137 13 [1,3,0,7,0,0,10,12,5,11,0,9,6,2] [] Required := by
  refine collision 7 9 11 14 17 ?_
  decide +kernel

theorem step17800 : Forces 15 137 13 [1,3,0,7,0,0,10,0,5,11,12,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step8885 : Forces 15 137 12 [1,3,0,7,0,0,10,0,5,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step17795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17796⟩, True.intro⟩, step17797⟩, step17798⟩, True.intro⟩, step17799⟩, True.intro⟩, True.intro⟩, step17800⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8886 : Forces 15 137 12 [1,3,0,7,0,0,10,0,5,0,11,9,6,2] [] Required := by
  refine priced 10002 [(408,p 0x3a6a925ca41c9a239482c518828c2),(204,p 0x325a9254941c89e39482c418820c2),(612,p 0x2e5a9254941c89e314824418820c2),(205,p 0x2e5a924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step3969 : Forces 15 137 11 [1,3,0,7,0,0,10,0,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step8880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8881⟩, True.intro⟩, step8882⟩, step8883⟩, True.intro⟩, step8884⟩, True.intro⟩, step8885⟩, step8886⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3970 : Forces 15 137 11 [1,3,0,7,0,0,0,10,5,0,0,9,6,2] [] Required := by
  refine collision 7 9 11 13 15 ?_
  decide +kernel

theorem step3971 : Forces 15 137 11 [1,3,0,7,0,0,0,0,5,10,0,9,6,2] [] Required := by
  refine collision 8 10 11 13 15 ?_
  decide +kernel

theorem step3972 : Forces 15 137 11 [1,3,0,7,0,0,0,0,5,0,10,9,6,2] [] Required := by
  refine priced 16 [(1,p 0x74c524baa9a2394834518828c2),(1,p 0x5cb524aa689e314824418820c2)] ?_
  decide +kernel

theorem step1997 : Forces 15 137 10 [1,3,0,7,0,0,0,0,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step3965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3966⟩, True.intro⟩, step3967⟩, step3968⟩, step3969⟩, step3970⟩, True.intro⟩, step3971⟩, step3972⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1334 : Forces 15 137 9 [1,3,0,7,0,0,0,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step1989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step1990⟩, True.intro⟩, step1991⟩, step1992⟩, step1993⟩, step1994⟩, True.intro⟩, step1995⟩, step1996⟩, step1997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step802 : Forces 15 137 8 [1,3,0,7,0,0,0,0,5,0,0,0,6,2] [] Required := by
  refine advance 12 14 ?_ step1334
  decide +kernel

theorem step1998 : Forces 15 137 10 [1,3,0,0,7,0,0,0,5,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x75d74c524baa990628f34518828c2),(2,p 0x75d5cb524aa688e628d24418820c2),(2,p 0x75754a5249a278c62891c318818c2)] ?_
  decide +kernel

theorem step3973 : Forces 15 137 11 [1,3,9,0,7,0,0,0,5,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925d54c831478c41852082902),(2,p 0x3aeae5a9255344731468841842082102),(2,p 0x3abaa52924d13c63142108)] ?_
  decide +kernel

theorem step3974 : Forces 15 137 11 [1,3,9,10,7,0,0,0,5,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x75d74c524baa99062873103186),(2,p 0x3aeae5a925534473143188),(2,p 0x1d5d529492689e318a)] ?_
  decide +kernel

theorem step3975 : Forces 15 137 11 [1,3,9,0,7,10,0,0,5,0,0,0,6,2] [] Required := by
  refine priced 10004 [(634,p 0x1d75d39492ea92730939478c41862083102),(98,p 0x1d7592d492ea92730939478c41862083102),(488,p 0xeaea94a4934473982108),(121,p 0x192d6b2639ce),(122,p 0x192d6b2239ce),(122,p 0x2d6b2239ce),(122,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step8887 : Forces 15 137 12 [1,3,9,0,7,0,10,0,5,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e4c831478c41852082902),(2,p 0x1d7572d492a4a0e44731468841842082102),(2,p 0x1d5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step8888 : Forces 15 137 12 [1,3,9,11,7,0,10,0,5,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c99062873103186),(2,p 0x1d7572d492a4a0e4473143188),(2,p 0xeaea94a49321071e318a)] ?_
  decide +kernel

theorem step8889 : Forces 15 137 12 [1,3,9,0,7,11,10,0,5,0,0,0,6,2] [] Required := by
  refine priced 10004 [(667,p 0xebae9ca497290712830941478e41862083102),(666,p 0x3abaa52924c841c2108),(667,p 0xb5ac4210)] ?_
  decide +kernel

theorem step8890 : Forces 15 137 12 [1,3,9,0,7,0,10,11,5,0,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xebac96a48a520528e4c831468a41852082902),(1,p 0x65754a524318c),(1,p 0x325ad6)] ?_
  decide +kernel

theorem step8891 : Forces 15 137 12 [1,3,9,0,7,0,10,0,5,11,0,0,6,2] [] Required := by
  refine priced 10003 [(529,p 0xeba72d439692e520e4c931478c41862083102),(318,p 0xeba62d42d692a520e44731468a41852082902),(158,p 0x1d2d6b26420e3c63142108),(106,p 0x1d2d6b1284063182108),(635,p 0xc96b589420318c)] ?_
  decide +kernel

theorem step8892 : Forces 15 137 12 [1,3,9,0,7,0,10,0,5,0,11,0,6,2] [] Required := by
  refine priced 9997 [(357,p 0xe9cc59d39492e5a0e4c931478c41862083102),(357,p 0xe9cc5992d492a4a0e4c731468a41852082902),(357,p 0xe9cc5972d492a4a0e44731458a41842082102),(1072,p 0x318c14a508420318c)] ?_
  decide +kernel

theorem step8893 : Forces 15 137 12 [1,3,9,0,7,0,10,0,5,0,0,11,6,2] [] Required := by
  refine priced 1 [(1,p 0x17294a1084063182108)] ?_
  decide +kernel

theorem step3976 : Forces 15 137 11 [1,3,9,0,7,0,10,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step8887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step8888⟩, True.intro⟩, step8889⟩, True.intro⟩, step8890⟩, True.intro⟩, step8891⟩, step8892⟩, step8893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3977 : Forces 15 137 11 [1,3,9,0,7,0,0,10,5,0,0,0,6,2] [] Required := by
  refine priced 10001 [(333,p 0x1d75d314916a4154c831468a41852082902),(334,p 0x1d7592d4916a4154c831468a41852082902),(333,p 0x1d7572d4914a41344731458a41852082902),(333,p 0xeaea94a4913463142108),(1000,p 0x32b94a50f3463142108),(334,p 0x657294a1e318c)] ?_
  decide +kernel

theorem step3978 : Forces 15 137 11 [1,3,9,0,7,0,0,0,5,10,0,0,6,2] [] Required := by
  refine priced 10001 [(313,p 0x1d74e5a872d265754931478c41862083102),(208,p 0x1d74e5a872d25d54c931478c41862083102),(312,p 0x1d74c5a85ad255544731468a41852082902),(313,p 0x3a5ad64d13c63142108),(104,p 0xe96b5933c63182108)] ?_
  decide +kernel

theorem step3979 : Forces 15 137 11 [1,3,9,0,7,0,0,0,5,0,10,0,6,2] [] Required := by
  refine priced 9998 [(526,p 0x1d398b3a72925d74c931478c41862083102),(263,p 0x1d398b325a9255344731468a41852082902),(132,p 0x1d398b2e5a925533c731458a41842082102),(395,p 0x18c60a52899e318c),(658,p 0xc63089e318c)] ?_
  decide +kernel

theorem step3980 : Forces 15 137 11 [1,3,9,0,7,0,0,0,5,0,0,10,6,2] [] Required := by
  refine priced 11 [(1,p 0xeae5a925533c731458a41852082902),(2,p 0xcaa52924cf3c63142108),(1,p 0x2ea94a4933c63182108)] ?_
  decide +kernel

theorem step1999 : Forces 15 137 10 [1,3,9,0,7,0,0,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step3973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step3974⟩, True.intro⟩, step3975⟩, step3976⟩, step3977⟩, True.intro⟩, step3978⟩, step3979⟩, step3980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2000 : Forces 15 137 10 [1,3,0,9,7,0,0,0,5,0,0,0,6,2] [] Required := by
  refine priced 10001 [(49,p 0x3aeba62925d54c9314418834618830c2),(728,p 0x3aeba62925d54c8314398834518828c2),(48,p 0x3aeb25a925554c8314398834518828c2),(97,p 0x3aeb25a925554c831439882c518828c2),(49,p 0x3aeb25a925534c831439882c518828c2),(48,p 0x3acaa52925533c631431882c418820c2),(49,p 0xe63089e318c)] ?_
  decide +kernel

theorem step2001 : Forces 15 137 10 [1,3,0,0,7,9,0,0,5,0,0,0,6,2] [] Required := by
  refine priced 10004 [(137,p 0x3aeba729265728e612729134618830c2),(546,p 0x3aeba6a925d524e612728f34618830c2),(76,p 0x3aeae5a9255324e610728d2c418820c2),(30,p 0x3aeae52924d320e60e728b1c318818c2),(395,p 0x1d65529492688e73091c318818c2)] ?_
  decide +kernel

end Pure15L137
