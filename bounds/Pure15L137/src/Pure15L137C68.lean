import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4498 : Forces 15 137 11 [1,3,0,6,0,0,9,0,8,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c9a2394834518828c2),(2,p 0x3aeae5a9254941c89e314824418820c2),(2,p 0xeaea94a49321071e314a1c318818c2)] ?_
  decide +kernel

theorem step4499 : Forces 15 137 11 [1,3,10,6,0,0,9,0,8,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e4d11ca40c51852882942),(2,p 0x3aeae5a9254941c89e3148),(2,p 0xeaea94a49321071e314a)] ?_
  decide +kernel

theorem step4500 : Forces 15 137 11 [1,3,0,6,10,0,9,0,8,0,0,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x1d75d31492e520e4c8314398834518828c2),(527,p 0x1d75931492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step9840 : Forces 15 137 12 [1,3,0,6,0,10,9,0,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e250622394834518828c2),(2,p 0x1d7572d492a4a0e21061e314824418820c2),(2,p 0x3abaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step9841 : Forces 15 137 12 [1,3,11,6,0,10,9,0,8,0,0,0,5,2] [] Required := by
  refine priced 10002 [(37,p 0xebae9ca4972d0716831524a41051872883942),(224,p 0xebae9ca49729071483111ca40e51872883942),(1061,p 0x1d7572d492a4a0e21061e3148),(168,p 0x3abaa52924c841c314a)] ?_
  decide +kernel

theorem step9842 : Forces 15 137 12 [1,3,0,6,11,10,9,0,8,0,0,0,5,2] [] Required := by
  refine priced 25 [(1,p 0xebae9ca49729071483094144a083c718838c2),(1,p 0x75d74c524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step9843 : Forces 15 137 12 [1,3,0,6,0,10,9,11,8,0,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step9844 : Forces 15 137 12 [1,3,0,6,0,10,9,0,8,11,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step9845 : Forces 15 137 12 [1,3,0,6,0,10,9,0,8,0,11,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d31492e520e250622394834518828c2),(1,p 0xe9cc5972d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step18832 : Forces 15 137 13 [1,3,0,6,0,10,9,0,8,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step18833 : Forces 15 137 13 [1,3,12,6,0,10,9,0,8,0,0,11,5,2] [] Required := by
  refine collision 2 4 11 14 18 ?_
  decide +kernel

theorem step18834 : Forces 15 137 13 [1,3,0,6,12,10,9,0,8,0,0,11,5,2] [] Required := by
  refine collision 3 5 11 14 18 ?_
  decide +kernel

theorem step18835 : Forces 15 137 13 [1,3,0,6,0,10,9,12,8,0,0,11,5,2] [] Required := by
  refine priced 7 [(1,p 0x1d64b524529029471e39482c418820c2)] ?_
  decide +kernel

theorem step29332 : Forces 15 137 14 [1,3,0,6,0,10,9,0,8,12,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step29333 : Forces 15 137 14 [1,3,13,6,0,10,9,0,8,12,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step29334 : Forces 15 137 14 [1,3,0,6,13,10,9,0,8,12,0,11,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step35713 : Forces 15 137 15 [1,3,0,6,0,10,9,13,8,12,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35714 : Forces 15 137 15 [1,3,14,6,0,10,9,13,8,12,0,11,5,2] [] Required := by
  refine collision 0 3 11 14 18 ?_
  decide +kernel

theorem step35715 : Forces 15 137 15 [1,3,0,6,14,10,9,13,8,12,0,11,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step35716 : Forces 15 137 15 [1,3,0,6,0,10,9,13,8,12,14,11,5,2] [] Required := by
  refine collision 5 8 10 14 32 ?_
  decide +kernel

theorem step29335 : Forces 15 137 14 [1,3,0,6,0,10,9,13,8,12,0,11,5,2] [] Required := by
  refine splitGap ?_ step35713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35714⟩, True.intro⟩, step35715⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35716⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29336 : Forces 15 137 14 [1,3,0,6,0,10,9,0,8,12,13,11,5,2] [] Required := by
  refine priced 10002 [(294,p 0x2a520e25061e394834518828c2),(588,p 0x2a4a0e25061e394824418820c2),(589,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step18836 : Forces 15 137 13 [1,3,0,6,0,10,9,0,8,12,0,11,5,2] [] Required := by
  refine splitGap ?_ step29332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29333⟩, True.intro⟩, step29334⟩, True.intro⟩, True.intro⟩, step29335⟩, True.intro⟩, True.intro⟩, step29336⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18837 : Forces 15 137 13 [1,3,0,6,0,10,9,0,8,0,12,11,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d31492e520e250622394834518828c2),(1,p 0x172d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step9846 : Forces 15 137 12 [1,3,0,6,0,10,9,0,8,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step18832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18833⟩, True.intro⟩, step18834⟩, True.intro⟩, True.intro⟩, step18835⟩, True.intro⟩, step18836⟩, step18837⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4501 : Forces 15 137 11 [1,3,0,6,0,10,9,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step9840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9841⟩, True.intro⟩, step9842⟩, True.intro⟩, True.intro⟩, step9843⟩, True.intro⟩, step9844⟩, step9845⟩, step9846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9847 : Forces 15 137 12 [1,3,0,6,0,0,9,10,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a40a51c9a2394834518828c2),(2,p 0xebab96a48a52089e314824418820c2),(2,p 0x1d5d529491e314a1c318818c2)] ?_
  decide +kernel

theorem step9848 : Forces 15 137 12 [1,3,11,6,0,0,9,10,8,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xebae98a48b520528e4d11ca40c51852882942),(2,p 0xebab96a48a52089e3148),(2,p 0x1d5d529491e314a)] ?_
  decide +kernel

theorem step9849 : Forces 15 137 12 [1,3,0,6,11,0,9,10,8,0,0,0,5,2] [] Required := by
  refine priced 10003 [(769,p 0xebae98a48b520528e4c8314398834518828c2),(257,p 0xebab96a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step9850 : Forces 15 137 12 [1,3,0,6,0,11,9,10,8,0,0,0,5,2] [] Required := by
  refine priced 10003 [(278,p 0xebae9ca48c5205a8e294626494834618830c2),(833,p 0x3aeae5a9229481e314824418820c2),(278,p 0x3acae529229481e314824418820c2),(278,p 0xc6305294)] ?_
  decide +kernel

theorem step9851 : Forces 15 137 12 [1,3,0,6,0,0,9,10,8,11,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step9852 : Forces 15 137 12 [1,3,0,6,0,0,9,10,8,0,11,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d314916a40a51c9a2394834518828c2),(1,p 0x74e62cb96a48a52089e314824418820c2)] ?_
  decide +kernel

theorem step9853 : Forces 15 137 12 [1,3,0,6,0,0,9,10,8,0,0,11,5,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step4502 : Forces 15 137 11 [1,3,0,6,0,0,9,10,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step9847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9848⟩, True.intro⟩, step9849⟩, step9850⟩, True.intro⟩, True.intro⟩, True.intro⟩, step9851⟩, step9852⟩, step9853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9854 : Forces 15 137 12 [1,3,0,6,0,0,9,0,8,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c9a2394834518828c2),(2,p 0x1d74b5a85ad254941c89e314824418820c2),(2,p 0xe96b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step9855 : Forces 15 137 12 [1,3,11,6,0,0,9,0,8,10,0,0,5,2] [] Required := by
  refine priced 10004 [(380,p 0xeba72d439692e5a0e55120a40e51872883942),(126,p 0xeb25ad44c841c7962948),(1519,p 0xeae5ad44c841c7962948),(127,p 0x3ab96b5084207962948)] ?_
  decide +kernel

theorem step9856 : Forces 15 137 12 [1,3,0,6,11,0,9,0,8,10,0,0,5,2] [] Required := by
  refine priced 10003 [(208,p 0xeba72d435692e520e549314398834518828c2),(417,p 0xeba72d431692e520e4c8314398834518828c2),(417,p 0xeba62d42d692a520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step18838 : Forces 15 137 13 [1,3,0,6,0,11,9,0,8,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step18839 : Forces 15 137 13 [1,3,12,6,0,11,9,0,8,10,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step18840 : Forces 15 137 13 [1,3,0,6,12,11,9,0,8,10,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step18841 : Forces 15 137 13 [1,3,0,6,0,11,9,12,8,10,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step18842 : Forces 15 137 13 [1,3,0,6,0,11,9,0,8,10,12,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62c731431892e520e250622394834518828c2),(1,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step29337 : Forces 15 137 14 [1,3,0,6,0,11,9,0,8,10,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step29338 : Forces 15 137 14 [1,3,13,6,0,11,9,0,8,10,0,12,5,2] [] Required := by
  refine collision 2 4 11 14 19 ?_
  decide +kernel

theorem step29339 : Forces 15 137 14 [1,3,0,6,13,11,9,0,8,10,0,12,5,2] [] Required := by
  refine collision 3 5 11 14 19 ?_
  decide +kernel

theorem step35717 : Forces 15 137 15 [1,3,0,6,0,11,9,13,8,10,0,12,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35718 : Forces 15 137 15 [1,3,14,6,0,11,9,13,8,10,0,12,5,2] [] Required := by
  refine collision 1 3 11 13 17 ?_
  decide +kernel

theorem step35719 : Forces 15 137 15 [1,3,0,6,14,11,9,13,8,10,0,12,5,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step35720 : Forces 15 137 15 [1,3,0,6,0,11,9,13,8,10,14,12,5,2] [] Required := by
  refine collision 5 8 10 14 33 ?_
  decide +kernel

theorem step29340 : Forces 15 137 14 [1,3,0,6,0,11,9,13,8,10,0,12,5,2] [] Required := by
  refine splitGap ?_ step35717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35718⟩, True.intro⟩, step35719⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35720⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29341 : Forces 15 137 14 [1,3,0,6,0,11,9,0,8,10,13,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step18843 : Forces 15 137 13 [1,3,0,6,0,11,9,0,8,10,0,12,5,2] [] Required := by
  refine splitGap ?_ step29337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29338⟩, True.intro⟩, step29339⟩, True.intro⟩, True.intro⟩, step29340⟩, True.intro⟩, True.intro⟩, step29341⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9857 : Forces 15 137 12 [1,3,0,6,0,11,9,0,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step18838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18839⟩, True.intro⟩, step18840⟩, True.intro⟩, True.intro⟩, step18841⟩, True.intro⟩, True.intro⟩, step18842⟩, step18843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18844 : Forces 15 137 13 [1,3,0,6,0,0,9,11,8,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d396a18b48b5a09a2394834518828c2),(2,p 0x3ae96b50b5a489e314824418820c2),(2,p 0x1d2d6b1e314a1c318818c2)] ?_
  decide +kernel

theorem step18845 : Forces 15 137 13 [1,3,12,6,0,0,9,11,8,10,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step18846 : Forces 15 137 13 [1,3,0,6,12,0,9,11,8,10,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step18847 : Forces 15 137 13 [1,3,0,6,0,12,9,11,8,10,0,0,5,2] [] Required := by
  refine priced 10002 [(123,p 0x3ae9cb50e5a45ad02d6726414834618830c2),(618,p 0x1d74e5a862d22d682239482c518828c2),(494,p 0x7592d6a1a314824418820c2)] ?_
  decide +kernel

theorem step18848 : Forces 15 137 13 [1,3,0,6,0,0,9,11,8,10,12,0,5,2] [] Required := by
  refine priced 10003 [(164,p 0x1d398b1cc50e624aa6414834618830c2),(164,p 0x1d398b1cc50c6249a2394834518828c2),(164,p 0x1d398b1cc50c62499e394834518828c2),(164,p 0xe9cc58e62899e39482c518828c2),(109,p 0xe9cc58c62899e39482c518828c2),(55,p 0xe9cc58c62899e394824418820c2),(328,p 0x74e62c89a314824418820c2),(163,p 0xc630318c)] ?_
  decide +kernel

theorem step18849 : Forces 15 137 13 [1,3,0,6,0,0,9,11,8,10,0,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step9858 : Forces 15 137 12 [1,3,0,6,0,0,9,11,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step18844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18845⟩, True.intro⟩, step18846⟩, step18847⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18848⟩, step18849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9859 : Forces 15 137 12 [1,3,0,6,0,0,9,0,8,10,11,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc58e62863125ca41c9a2394834518828c2),(1,p 0x3a731654941c89e314824418820c2)] ?_
  decide +kernel

theorem step9860 : Forces 15 137 12 [1,3,0,6,0,0,9,0,8,10,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step4503 : Forces 15 137 11 [1,3,0,6,0,0,9,0,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step9854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9855⟩, True.intro⟩, step9856⟩, step9857⟩, True.intro⟩, step9858⟩, True.intro⟩, True.intro⟩, step9859⟩, step9860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4504 : Forces 15 137 11 [1,3,0,6,0,0,9,0,8,0,10,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b3a62925ca41c9a2394834518828c2),(1,p 0x1d398b2e5a9254941c89e314824418820c2)] ?_
  decide +kernel

theorem step9861 : Forces 15 137 12 [1,3,0,6,0,0,9,0,8,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c9a2394834518828c2),(2,p 0xeae5a9254941c89e314824418820c2),(2,p 0x2ea94a49321071e314a1c318818c2)] ?_
  decide +kernel

theorem step9862 : Forces 15 137 12 [1,3,11,6,0,0,9,0,8,0,0,10,5,2] [] Required := by
  refine collision 2 4 11 14 17 ?_
  decide +kernel

theorem step9863 : Forces 15 137 12 [1,3,0,6,11,0,9,0,8,0,0,10,5,2] [] Required := by
  refine collision 3 5 11 14 17 ?_
  decide +kernel

theorem step18850 : Forces 15 137 13 [1,3,0,6,0,11,9,0,8,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step18851 : Forces 15 137 13 [1,3,12,6,0,11,9,0,8,0,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step18852 : Forces 15 137 13 [1,3,0,6,12,11,9,0,8,0,0,10,5,2] [] Required := by
  refine priced 10001 [(323,p 0x3ae9ca497290714830941442083c618830c2),(322,p 0x3ae9ca4972907148309414420834618830c2),(323,p 0xeae52924c941c420c24418820c2)] ?_
  decide +kernel

theorem step18853 : Forces 15 137 13 [1,3,0,6,0,11,9,12,8,0,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step18854 : Forces 15 137 13 [1,3,0,6,0,11,9,0,8,12,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step18855 : Forces 15 137 13 [1,3,0,6,0,11,9,0,8,0,12,10,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d31492e520e250622394834518828c2),(1,p 0x172d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step9864 : Forces 15 137 12 [1,3,0,6,0,11,9,0,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step18850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18851⟩, True.intro⟩, step18852⟩, True.intro⟩, True.intro⟩, step18853⟩, True.intro⟩, step18854⟩, step18855⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18856 : Forces 15 137 13 [1,3,0,6,0,0,9,11,8,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a40a51c9a2394834518828c2),(2,p 0x3ab96a48a52089e314824418820c2),(2,p 0x5d529491e314a1c318818c2)] ?_
  decide +kernel

theorem step18857 : Forces 15 137 13 [1,3,12,6,0,0,9,11,8,0,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step18858 : Forces 15 137 13 [1,3,0,6,12,0,9,11,8,0,0,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x3ae96a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step29342 : Forces 15 137 14 [1,3,0,6,0,12,9,11,8,0,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d74c5245a90294722394834518828c2),(2,p 0xeae5a9229481e314824418820c2),(2,p 0x1754a524314a1c318818c2)] ?_
  decide +kernel

theorem step29343 : Forces 15 137 14 [1,3,13,6,0,12,9,11,8,0,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step29344 : Forces 15 137 14 [1,3,0,6,13,12,9,11,8,0,0,10,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step29345 : Forces 15 137 14 [1,3,0,6,0,12,9,11,8,13,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step29346 : Forces 15 137 14 [1,3,0,6,0,12,9,11,8,0,13,10,5,2] [] Required := by
  refine collision 6 9 10 13 28 ?_
  decide +kernel

theorem step18859 : Forces 15 137 13 [1,3,0,6,0,12,9,11,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step29342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29343⟩, True.intro⟩, step29344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29345⟩, step29346⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18860 : Forces 15 137 13 [1,3,0,6,0,0,9,11,8,12,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step18861 : Forces 15 137 13 [1,3,0,6,0,0,9,11,8,0,12,10,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d314916a40a51c9a2394834518828c2),(1,p 0xb96a48a52089e314824418820c2)] ?_
  decide +kernel

theorem step9865 : Forces 15 137 12 [1,3,0,6,0,0,9,11,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step18856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18857⟩, True.intro⟩, step18858⟩, step18859⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18860⟩, step18861⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18862 : Forces 15 137 13 [1,3,0,6,0,0,9,0,8,11,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c9a2394834518828c2),(2,p 0x74b5a85ad254941c89e314824418820c2),(2,p 0x16b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step18863 : Forces 15 137 13 [1,3,12,6,0,0,9,0,8,11,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step18864 : Forces 15 137 13 [1,3,0,6,12,0,9,0,8,11,0,10,5,2] [] Required := by
  refine priced 9997 [(112,p 0x3a72d439692e520e549314418834618830c2),(562,p 0x3a72d431692e520e4c8314398834518828c2),(337,p 0x3a62d42d692a520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step29347 : Forces 15 137 14 [1,3,0,6,0,12,9,0,8,11,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step29348 : Forces 15 137 14 [1,3,13,6,0,12,9,0,8,11,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step29349 : Forces 15 137 14 [1,3,0,6,13,12,9,0,8,11,0,10,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step29350 : Forces 15 137 14 [1,3,0,6,0,12,9,13,8,11,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step29351 : Forces 15 137 14 [1,3,0,6,0,12,9,0,8,11,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step18865 : Forces 15 137 13 [1,3,0,6,0,12,9,0,8,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step29347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29348⟩, True.intro⟩, step29349⟩, True.intro⟩, True.intro⟩, step29350⟩, True.intro⟩, True.intro⟩, step29351⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29352 : Forces 15 137 14 [1,3,0,6,0,0,9,12,8,11,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a09a2394834518828c2),(2,p 0xe96b50b5a489e314824418820c2),(2,p 0x2d6b1e314a1c318818c2)] ?_
  decide +kernel

theorem step29353 : Forces 15 137 14 [1,3,13,6,0,0,9,12,8,11,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step29354 : Forces 15 137 14 [1,3,0,6,13,0,9,12,8,11,0,10,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step35721 : Forces 15 137 15 [1,3,0,6,0,13,9,12,8,11,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35722 : Forces 15 137 15 [1,3,14,6,0,13,9,12,8,11,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step35723 : Forces 15 137 15 [1,3,0,6,14,13,9,12,8,11,0,10,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step35724 : Forces 15 137 15 [1,3,0,6,0,13,9,12,8,11,14,10,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step29355 : Forces 15 137 14 [1,3,0,6,0,13,9,12,8,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step35721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35722⟩, True.intro⟩, step35723⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35724⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29356 : Forces 15 137 14 [1,3,0,6,0,0,9,12,8,11,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step18866 : Forces 15 137 13 [1,3,0,6,0,0,9,12,8,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step29352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29353⟩, True.intro⟩, step29354⟩, step29355⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29356⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18867 : Forces 15 137 13 [1,3,0,6,0,0,9,0,8,11,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step9866 : Forces 15 137 12 [1,3,0,6,0,0,9,0,8,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step18862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18863⟩, True.intro⟩, step18864⟩, step18865⟩, True.intro⟩, step18866⟩, True.intro⟩, True.intro⟩, step18867⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9867 : Forces 15 137 12 [1,3,0,6,0,0,9,0,8,0,11,10,5,2] [] Required := by
  refine priced 16 [(1,p 0x3a62925ca41c9a2394834518828c2),(1,p 0x2e5a9254941c89e314824418820c2)] ?_
  decide +kernel

theorem step4505 : Forces 15 137 11 [1,3,0,6,0,0,9,0,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step9861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9862⟩, True.intro⟩, step9863⟩, step9864⟩, True.intro⟩, step9865⟩, True.intro⟩, step9866⟩, step9867⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2215 : Forces 15 137 10 [1,3,0,6,0,0,9,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step4498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4499⟩, True.intro⟩, step4500⟩, step4501⟩, True.intro⟩, step4502⟩, True.intro⟩, step4503⟩, step4504⟩, step4505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4506 : Forces 15 137 11 [1,3,0,6,0,0,0,9,8,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62922d482a9a2394834518828c2),(2,p 0x3aeae5a9229482689e314824418820c2),(2,p 0x75754a52489e314a1c318818c2)] ?_
  decide +kernel

theorem step4507 : Forces 15 137 11 [1,3,10,6,0,0,0,9,8,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d75d314916a4154d11ca40c51852882942),(2,p 0x3aeae5a9229482689e3148),(2,p 0x75754a52489e314a)] ?_
  decide +kernel

theorem step4508 : Forces 15 137 11 [1,3,0,6,10,0,0,9,8,0,0,0,5,2] [] Required := by
  refine priced 9999 [(69,p 0x1d75d314916a4154c9314418834618830c2),(137,p 0x1d75d314916a4154c8314418834518828c2),(574,p 0x1d75d314916a4154c8314398834518828c2),(137,p 0x1d7592d4914a4154c831439882c518828c2),(92,p 0x1d757294914a41344731431882c518828c2)] ?_
  decide +kernel

theorem step9868 : Forces 15 137 12 [1,3,0,6,0,10,0,9,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a41524e622394834518828c2),(2,p 0x1d7572d4914a41320e61e314824418820c2),(2,p 0x3abaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step9869 : Forces 15 137 12 [1,3,11,6,0,10,0,9,8,0,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step9870 : Forces 15 137 12 [1,3,0,6,11,10,0,9,8,0,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step9871 : Forces 15 137 12 [1,3,0,6,0,10,11,9,8,0,0,0,5,2] [] Required := by
  refine priced 10003 [(278,p 0xebae9ca48c5205a8e294626494834618830c2),(833,p 0x3aeae5a9229481e314824418820c2),(278,p 0x3acae529229481e314824418820c2),(278,p 0xc6305294)] ?_
  decide +kernel

theorem step9872 : Forces 15 137 12 [1,3,0,6,0,10,0,9,8,11,0,0,5,2] [] Required := by
  refine priced 84 [(2,p 0xeba72d4396918b41728e626414834618830c2),(2,p 0xeba72d4396918b41528e626414834618830c2),(1,p 0x75d2d6a16b49320e61a314824418820c2),(5,p 0x3ad96b51320e61a314824418820c2)] ?_
  decide +kernel

theorem step9873 : Forces 15 137 12 [1,3,0,6,0,10,0,9,8,0,11,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d314916a41524e622394834518828c2),(1,p 0xe9cc5972d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step9874 : Forces 15 137 12 [1,3,0,6,0,10,0,9,8,0,0,11,5,2] [] Required := by
  refine priced 10005 [(152,p 0x75d394918a41728e626494834618830c2),(303,p 0x75d394918a41528e626414834618830c2),(454,p 0x757294914a41320e61a314824418820c2),(303,p 0x6d7294914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step4509 : Forces 15 137 11 [1,3,0,6,0,10,0,9,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step9868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9869⟩, True.intro⟩, step9870⟩, True.intro⟩, step9871⟩, True.intro⟩, True.intro⟩, step9872⟩, step9873⟩, step9874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9875 : Forces 15 137 12 [1,3,0,6,0,0,10,9,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a40a51c9a2394834518828c2),(2,p 0xebab96a48a52089e314824418820c2),(2,p 0x1d5d529491e314a1c318818c2)] ?_
  decide +kernel

theorem step9876 : Forces 15 137 12 [1,3,11,6,0,0,10,9,8,0,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step9877 : Forces 15 137 12 [1,3,0,6,11,0,10,9,8,0,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step9878 : Forces 15 137 12 [1,3,0,6,0,11,10,9,8,0,0,0,5,2] [] Required := by
  refine priced 10003 [(278,p 0xebae9ca48c5205a8e294626494834618830c2),(833,p 0x3aeae5a9229481e314824418820c2),(278,p 0x3acae529229481e314824418820c2),(278,p 0xc6305294)] ?_
  decide +kernel

theorem step9879 : Forces 15 137 12 [1,3,0,6,0,0,10,9,8,11,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step9880 : Forces 15 137 12 [1,3,0,6,0,0,10,9,8,0,11,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d314916a40a51c9a2394834518828c2),(1,p 0x74e62cb96a48a52089e314824418820c2)] ?_
  decide +kernel

theorem step18868 : Forces 15 137 13 [1,3,0,6,0,0,10,9,8,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a40a51c9a2394834518828c2),(2,p 0x3ab96a48a52089e314824418820c2),(2,p 0x5d529491e314a1c318818c2)] ?_
  decide +kernel

theorem step18869 : Forces 15 137 13 [1,3,12,6,0,0,10,9,8,0,0,11,5,2] [] Required := by
  refine collision 2 4 11 14 18 ?_
  decide +kernel

theorem step18870 : Forces 15 137 13 [1,3,0,6,12,0,10,9,8,0,0,11,5,2] [] Required := by
  refine collision 3 5 11 14 18 ?_
  decide +kernel

theorem step18871 : Forces 15 137 13 [1,3,0,6,0,12,10,9,8,0,0,11,5,2] [] Required := by
  refine priced 10002 [(196,p 0x3ae9ca48c5205a8e294626494834618830c2),(196,p 0x1d64b524529029472239482c518828c2),(784,p 0x1d5cb524529029471e314824418820c2),(197,p 0xeae529229481e314824418820c2)] ?_
  decide +kernel

theorem step29357 : Forces 15 137 14 [1,3,0,6,0,0,10,9,8,12,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a09a2394834518828c2),(2,p 0xe96b50b5a489e314824418820c2),(2,p 0x2d6b1e314a1c318818c2)] ?_
  decide +kernel

theorem step29358 : Forces 15 137 14 [1,3,13,6,0,0,10,9,8,12,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step29359 : Forces 15 137 14 [1,3,0,6,13,0,10,9,8,12,0,11,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step35725 : Forces 15 137 15 [1,3,0,6,0,13,10,9,8,12,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35726 : Forces 15 137 15 [1,3,14,6,0,13,10,9,8,12,0,11,5,2] [] Required := by
  refine collision 0 3 11 14 18 ?_
  decide +kernel

theorem step35727 : Forces 15 137 15 [1,3,0,6,14,13,10,9,8,12,0,11,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step35728 : Forces 15 137 15 [1,3,0,6,0,13,10,9,8,12,14,11,5,2] [] Required := by
  refine collision 5 8 10 14 32 ?_
  decide +kernel

theorem step29360 : Forces 15 137 14 [1,3,0,6,0,13,10,9,8,12,0,11,5,2] [] Required := by
  refine splitGap ?_ step35725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35726⟩, True.intro⟩, step35727⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29361 : Forces 15 137 14 [1,3,0,6,0,0,10,9,8,12,13,11,5,2] [] Required := by
  refine collision 7 10 10 13 29 ?_
  decide +kernel

theorem step18872 : Forces 15 137 13 [1,3,0,6,0,0,10,9,8,12,0,11,5,2] [] Required := by
  refine splitGap ?_ step29357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29358⟩, True.intro⟩, step29359⟩, step29360⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29361⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18873 : Forces 15 137 13 [1,3,0,6,0,0,10,9,8,0,12,11,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d314916a40a51c9a2394834518828c2),(1,p 0xb96a48a52089e314824418820c2)] ?_
  decide +kernel

theorem step9881 : Forces 15 137 12 [1,3,0,6,0,0,10,9,8,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step18868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18869⟩, True.intro⟩, step18870⟩, step18871⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18872⟩, step18873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4510 : Forces 15 137 11 [1,3,0,6,0,0,10,9,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step9875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9876⟩, True.intro⟩, step9877⟩, step9878⟩, True.intro⟩, True.intro⟩, True.intro⟩, step9879⟩, step9880⟩, step9881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9882 : Forces 15 137 12 [1,3,0,6,0,0,0,9,8,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d682a9a2394834518828c2),(2,p 0xeba5ad42d692689e314824418820c2),(2,p 0x74b5ac89e314a1c318818c2)] ?_
  decide +kernel

theorem step9883 : Forces 15 137 12 [1,3,11,6,0,0,0,9,8,10,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step9884 : Forces 15 137 12 [1,3,0,6,11,0,0,9,8,10,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step9885 : Forces 15 137 12 [1,3,0,6,0,11,0,9,8,10,0,0,5,2] [] Required := by
  refine priced 84 [(2,p 0xeba72d4396918b41728e626414834618830c2),(2,p 0xeba72d4396918b41528e626414834618830c2),(1,p 0x75d2d6a16b49320e61a314824418820c2),(5,p 0x3ad96b51320e61a314824418820c2)] ?_
  decide +kernel

theorem step9886 : Forces 15 137 12 [1,3,0,6,0,0,11,9,8,10,0,0,5,2] [] Required := by
  refine priced 10000 [(175,p 0xeba72d4396918b40b59caa6414834618830c2),(527,p 0x75d396a18b48b5a09a239482c518828c2),(526,p 0x1d64b5a889a314824418820c2)] ?_
  decide +kernel

theorem step9887 : Forces 15 137 12 [1,3,0,6,0,0,0,9,8,10,11,0,5,2] [] Required := by
  refine priced 10003 [(164,p 0x74e62c731439892aaa6414834618830c2),(164,p 0x74e62c731431892a9a2394834518828c2),(164,p 0x74e62c731431892a99e394834518828c2),(164,p 0x3a7316398a2a99e39482c518828c2),(109,p 0x3a7316318a2a99e39482c518828c2),(55,p 0x3a7316318a2a99e394824418820c2),(328,p 0x1d398b2689a314824418820c2),(163,p 0x318c1e318c)] ?_
  decide +kernel

theorem step9888 : Forces 15 137 12 [1,3,0,6,0,0,0,9,8,10,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step4511 : Forces 15 137 11 [1,3,0,6,0,0,0,9,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step9882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9883⟩, True.intro⟩, step9884⟩, step9885⟩, step9886⟩, True.intro⟩, True.intro⟩, True.intro⟩, step9887⟩, step9888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4512 : Forces 15 137 11 [1,3,0,6,0,0,0,9,8,0,10,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b3a62922d482a9a2394834518828c2),(1,p 0x1d398b2e5a9229482689e314824418820c2)] ?_
  decide +kernel

theorem step4513 : Forces 15 137 11 [1,3,0,6,0,0,0,9,8,0,0,10,5,2] [] Required := by
  refine collision 7 9 11 14 17 ?_
  decide +kernel

theorem step2216 : Forces 15 137 10 [1,3,0,6,0,0,0,9,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step4506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4507⟩, True.intro⟩, step4508⟩, step4509⟩, step4510⟩, True.intro⟩, True.intro⟩, step4511⟩, step4512⟩, step4513⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
