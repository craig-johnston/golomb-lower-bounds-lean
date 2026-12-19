import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28844 : Forces 14 118 11 [1,3,0,0,0,7,5,0,0,9,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step28845 : Forces 14 118 11 [1,3,10,0,0,7,5,0,0,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b5932108162108)] ?_
  decide +kernel

theorem step53217 : Forces 14 118 12 [1,3,0,10,0,7,5,0,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step53218 : Forces 14 118 12 [1,3,11,10,0,7,5,0,0,9,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x6cb5a8aa6420e21061e2948)] ?_
  decide +kernel

theorem step53219 : Forces 14 118 12 [1,3,0,10,11,7,5,0,0,9,0,6,2] [] Required := by
  refine priced 10001 [(97,p 0x366ad46d7290714830941442083c618830c2),(583,p 0x1b356a36a948389418420a2c518828c2),(291,p 0x1b356a2ea928388418420a24418820c2),(291,p 0xd9ab5154c941c420c24418820c2)] ?_
  decide +kernel

theorem step53220 : Forces 14 118 12 [1,3,0,10,0,7,5,11,0,9,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x366ad45ca4a0524e25262239482c418820c2),(1,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step135870 : Forces 14 118 14 [1,3,0,10,0,7,5,0,11,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step162418 : Forces 14 118 15 [1,3,13,10,0,7,5,0,11,9,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step162419 : Forces 14 118 15 [1,3,13,10,14,7,5,0,11,9,0,6,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step162420 : Forces 14 118 15 [1,3,13,10,0,7,5,14,11,9,0,6,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step162421 : Forces 14 118 15 [1,3,13,10,0,7,5,0,11,9,14,6,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step135871 : Forces 14 118 14 [1,3,13,10,0,7,5,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step162418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162419⟩, True.intro⟩, True.intro⟩, step162420⟩, True.intro⟩, True.intro⟩, step162421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135872 : Forces 14 118 14 [1,3,0,10,13,7,5,0,11,9,0,6,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step162422 : Forces 14 118 15 [1,3,0,10,0,7,5,13,11,9,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step162423 : Forces 14 118 15 [1,3,14,10,0,7,5,13,11,9,0,6,2] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step162424 : Forces 14 118 15 [1,3,0,10,14,7,5,13,11,9,0,6,2] [] Required := by
  refine collision 3 5 7 9 24 ?_
  decide +kernel

theorem step162425 : Forces 14 118 15 [1,3,0,10,0,7,5,13,11,9,14,6,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step135873 : Forces 14 118 14 [1,3,0,10,0,7,5,13,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step162422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162423⟩, True.intro⟩, step162424⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135874 : Forces 14 118 14 [1,3,0,10,0,7,5,0,11,9,13,6,2] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step92681 : Forces 14 118 13 [1,3,0,10,0,7,5,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step135870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135871⟩, True.intro⟩, step135872⟩, True.intro⟩, True.intro⟩, step135873⟩, True.intro⟩, True.intro⟩, step135874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53221 : Forces 14 118 12 [1,3,0,10,0,7,5,0,11,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step92681
  decide +kernel

theorem step53222 : Forces 14 118 12 [1,3,0,10,0,7,5,0,0,9,11,6,2] [] Required := by
  refine priced 10003 [(278,p 0xdaa520e250622394824418820c2),(278,p 0xbaa4a0e21061e394824418820c2),(833,p 0xba64a0e21061e394824418820c2),(278,p 0xba64a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step28846 : Forces 14 118 11 [1,3,0,10,0,7,5,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step53217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53218⟩, True.intro⟩, step53219⟩, True.intro⟩, True.intro⟩, step53220⟩, step53221⟩, True.intro⟩, step53222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53223 : Forces 14 118 12 [1,3,0,0,10,7,5,0,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step53224 : Forces 14 118 12 [1,3,11,0,10,7,5,0,0,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5ad64c84202108)] ?_
  decide +kernel

theorem step135875 : Forces 14 118 14 [1,3,0,11,10,7,5,0,0,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step135876 : Forces 14 118 14 [1,3,13,11,10,7,5,0,0,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step135877 : Forces 14 118 14 [1,3,0,11,10,7,5,13,0,9,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step135878 : Forces 14 118 14 [1,3,0,11,10,7,5,0,13,9,0,6,2] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step135879 : Forces 14 118 14 [1,3,0,11,10,7,5,0,0,9,13,6,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step92682 : Forces 14 118 13 [1,3,0,11,10,7,5,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step135875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135876⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135877⟩, step135878⟩, True.intro⟩, step135879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53225 : Forces 14 118 12 [1,3,0,11,10,7,5,0,0,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step92682
  decide +kernel

theorem step53226 : Forces 14 118 12 [1,3,0,0,10,7,5,11,0,9,0,6,2] [] Required := by
  refine priced 10000 [(816,p 0x1b356a2e5250292712930f2c418820c2),(408,p 0xd9ab515292812938d24418820c2),(409,p 0x6cb5a8a92940b1c318818c2),(204,p 0x2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step135880 : Forces 14 118 14 [1,3,0,0,10,7,5,0,11,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step135881 : Forces 14 118 14 [1,3,13,0,10,7,5,0,11,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step135882 : Forces 14 118 14 [1,3,0,13,10,7,5,0,11,9,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step162426 : Forces 14 118 15 [1,3,0,0,10,7,5,13,11,9,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step162427 : Forces 14 118 15 [1,3,14,0,10,7,5,13,11,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step162428 : Forces 14 118 15 [1,3,0,14,10,7,5,13,11,9,0,6,2] [] Required := by
  refine collision 3 5 7 9 24 ?_
  decide +kernel

theorem step162429 : Forces 14 118 15 [1,3,0,0,10,7,5,13,11,9,14,6,2] [] Required := by
  refine collision 4 7 10 13 22 ?_
  decide +kernel

theorem step135883 : Forces 14 118 14 [1,3,0,0,10,7,5,13,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step162426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162427⟩, step162428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135884 : Forces 14 118 14 [1,3,0,0,10,7,5,0,11,9,13,6,2] [] Required := by
  refine collision 4 7 9 11 22 ?_
  decide +kernel

theorem step92683 : Forces 14 118 13 [1,3,0,0,10,7,5,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step135880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135881⟩, step135882⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135883⟩, True.intro⟩, True.intro⟩, step135884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53227 : Forces 14 118 12 [1,3,0,0,10,7,5,0,11,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step92683
  decide +kernel

theorem step53228 : Forces 14 118 12 [1,3,0,0,10,7,5,0,0,9,11,6,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step28847 : Forces 14 118 11 [1,3,0,0,10,7,5,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step53223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53224⟩, step53225⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53226⟩, step53227⟩, True.intro⟩, step53228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28848 : Forces 14 118 11 [1,3,0,0,0,7,5,10,0,9,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c44d24418820c2),(834,p 0x366ad454a4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step53229 : Forces 14 118 12 [1,3,0,0,0,7,5,0,10,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step53230 : Forces 14 118 12 [1,3,11,0,0,7,5,0,10,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step135885 : Forces 14 118 14 [1,3,0,11,0,7,5,0,10,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step162430 : Forces 14 118 15 [1,3,13,11,0,7,5,0,10,9,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step162431 : Forces 14 118 15 [1,3,13,11,14,7,5,0,10,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4a94838a418420a)] ?_
  decide +kernel

theorem step162432 : Forces 14 118 15 [1,3,13,11,0,7,5,14,10,9,0,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step162433 : Forces 14 118 15 [1,3,13,11,0,7,5,0,10,9,14,6,2] [] Required := by
  refine priced 10 [(1,p 0x2a4a0e21061e3148),(1,p 0x26420e21061e3148)] ?_
  decide +kernel

theorem step135886 : Forces 14 118 14 [1,3,13,11,0,7,5,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step162430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162431⟩, True.intro⟩, True.intro⟩, step162432⟩, True.intro⟩, True.intro⟩, step162433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135887 : Forces 14 118 14 [1,3,0,11,13,7,5,0,10,9,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step135888 : Forces 14 118 14 [1,3,0,11,0,7,5,13,10,9,0,6,2] [] Required := by
  refine priced 10003 [(714,p 0x366ad42d692239482c418820c2),(715,p 0x366ad42d691e394824418820c2)] ?_
  decide +kernel

theorem step135889 : Forces 14 118 14 [1,3,0,11,0,7,5,0,10,9,13,6,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step92684 : Forces 14 118 13 [1,3,0,11,0,7,5,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step135885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135886⟩, True.intro⟩, step135887⟩, True.intro⟩, True.intro⟩, step135888⟩, True.intro⟩, True.intro⟩, step135889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53231 : Forces 14 118 12 [1,3,0,11,0,7,5,0,10,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step92684
  decide +kernel

theorem step135890 : Forces 14 118 14 [1,3,0,0,11,7,5,0,10,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step162434 : Forces 14 118 15 [1,3,13,0,11,7,5,0,10,9,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step162435 : Forces 14 118 15 [1,3,13,14,11,7,5,0,10,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4a94838a418420a)] ?_
  decide +kernel

theorem step162436 : Forces 14 118 15 [1,3,13,0,11,7,5,14,10,9,0,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step162437 : Forces 14 118 15 [1,3,13,0,11,7,5,0,10,9,14,6,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step135891 : Forces 14 118 14 [1,3,13,0,11,7,5,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step162434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step162435⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162436⟩, True.intro⟩, True.intro⟩, step162437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135892 : Forces 14 118 14 [1,3,0,13,11,7,5,0,10,9,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step135893 : Forces 14 118 14 [1,3,0,0,11,7,5,13,10,9,0,6,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step135894 : Forces 14 118 14 [1,3,0,0,11,7,5,0,10,9,13,6,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step92685 : Forces 14 118 13 [1,3,0,0,11,7,5,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step135890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135891⟩, step135892⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135893⟩, True.intro⟩, True.intro⟩, step135894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53232 : Forces 14 118 12 [1,3,0,0,11,7,5,0,10,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step92685
  decide +kernel

theorem step53233 : Forces 14 118 12 [1,3,0,0,0,7,5,11,10,9,0,6,2] [] Required := by
  refine priced 10002 [(500,p 0xd9ab50d5a45ad04cf34518828c2),(667,p 0x6cd5a85ad23cd24418820c2),(333,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step53234 : Forces 14 118 12 [1,3,0,0,0,7,5,0,10,9,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step28849 : Forces 14 118 11 [1,3,0,0,0,7,5,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step53229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53230⟩, step53231⟩, step53232⟩, True.intro⟩, True.intro⟩, step53233⟩, True.intro⟩, True.intro⟩, step53234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28850 : Forces 14 118 11 [1,3,0,0,0,7,5,0,0,9,10,6,2] [] Required := by
  refine priced 10002 [(476,p 0x1b54a41c4a0c44f24418820c2),(476,p 0x174c941c420c3cf24418820c2),(477,p 0x174c841c420c3cb24418820c2),(476,p 0x1544841c420c3cb1c318818c2)] ?_
  decide +kernel

theorem step15376 : Forces 14 118 10 [1,3,0,0,0,7,5,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step28844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28845⟩, step28846⟩, step28847⟩, True.intro⟩, True.intro⟩, step28848⟩, step28849⟩, True.intro⟩, step28850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28851 : Forces 14 118 11 [1,3,0,0,0,7,5,0,0,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c4a0c44f34518828c2),(2,p 0x6d554941c420c3cd24418820c2),(2,p 0x2a9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step28852 : Forces 14 118 11 [1,3,10,0,0,7,5,0,0,0,9,6,2] [] Required := by
  refine priced 1 [(1,p 0x154c84202108)] ?_
  decide +kernel

theorem step28853 : Forces 14 118 11 [1,3,0,10,0,7,5,0,0,0,9,6,2] [] Required := by
  refine priced 10002 [(417,p 0x36baa4a0e250622394824418820c2),(416,p 0x36ba64a0e25061e394824418820c2),(417,p 0x36ba64a0e21061e394824418820c2),(417,p 0x36aa64a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step28854 : Forces 14 118 11 [1,3,0,0,10,7,5,0,0,0,9,6,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step28855 : Forces 14 118 11 [1,3,0,0,0,7,5,10,0,0,9,6,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step53235 : Forces 14 118 12 [1,3,0,0,0,7,5,0,10,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step53236 : Forces 14 118 12 [1,3,11,0,0,7,5,0,10,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step53237 : Forces 14 118 12 [1,3,0,11,0,7,5,0,10,0,9,6,2] [] Required := by
  refine priced 6 [(1,p 0x1b2d49264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step135895 : Forces 14 118 14 [1,3,0,0,11,7,5,0,10,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step135896 : Forces 14 118 14 [1,3,13,0,11,7,5,0,10,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step162438 : Forces 14 118 15 [1,3,0,13,11,7,5,0,10,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step162439 : Forces 14 118 15 [1,3,14,13,11,7,5,0,10,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step162440 : Forces 14 118 15 [1,3,0,13,11,7,5,14,10,0,9,6,2] [] Required := by
  refine collision 3 5 7 9 24 ?_
  decide +kernel

theorem step162441 : Forces 14 118 15 [1,3,0,13,11,7,5,0,10,14,9,6,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step135897 : Forces 14 118 14 [1,3,0,13,11,7,5,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step162438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162439⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162440⟩, True.intro⟩, step162441⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135898 : Forces 14 118 14 [1,3,0,0,11,7,5,13,10,0,9,6,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step135899 : Forces 14 118 14 [1,3,0,0,11,7,5,0,10,13,9,6,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step92686 : Forces 14 118 13 [1,3,0,0,11,7,5,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step135895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135896⟩, step135897⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135898⟩, True.intro⟩, step135899⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53238 : Forces 14 118 12 [1,3,0,0,11,7,5,0,10,0,9,6,2] [] Required := by
  refine advance 5 7 ?_ step92686
  decide +kernel

theorem step53239 : Forces 14 118 12 [1,3,0,0,0,7,5,11,10,0,9,6,2] [] Required := by
  refine priced 16 [(2,p 0x6cb524529044d24418820c2),(1,p 0x52943491c318818c2),(1,p 0xa52869218c6)] ?_
  decide +kernel

theorem step53240 : Forces 14 118 12 [1,3,0,0,0,7,5,0,10,11,9,6,2] [] Required := by
  refine priced 6 [(1,p 0x54941c420c3cd24418820c2)] ?_
  decide +kernel

theorem step28856 : Forces 14 118 11 [1,3,0,0,0,7,5,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step53235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53236⟩, step53237⟩, step53238⟩, True.intro⟩, True.intro⟩, step53239⟩, True.intro⟩, step53240⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28857 : Forces 14 118 11 [1,3,0,0,0,7,5,0,0,10,9,6,2] [] Required := by
  refine priced 10002 [(476,p 0x1b54a41c4a0c44f24418820c2),(476,p 0x174c941c420c3cf24418820c2),(477,p 0x174c841c420c3cb24418820c2),(476,p 0x1544841c420c3cb1c318818c2)] ?_
  decide +kernel

theorem step15377 : Forces 14 118 10 [1,3,0,0,0,7,5,0,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step28851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28852⟩, step28853⟩, step28854⟩, True.intro⟩, True.intro⟩, step28855⟩, step28856⟩, step28857⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15378 : Forces 14 118 10 [1,3,0,0,0,0,5,7,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d2814939344f34518828c2),(2,p 0x1b6d529281293913cd24418820c2),(2,p 0xdaa992940f3491c318818c2)] ?_
  decide +kernel

theorem step15379 : Forces 14 118 10 [1,3,9,0,0,0,5,7,0,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step28858 : Forces 14 118 11 [1,3,0,9,0,0,5,7,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step28859 : Forces 14 118 11 [1,3,10,9,0,0,5,7,0,0,0,6,2] [] Required := by
  refine priced 10000 [(110,p 0x6db54a4a0524e4d118a40a51852882942),(663,p 0x6db54a4a04a4e44f18a40a51852882942),(56,p 0xdb6a94940949c89e3148),(552,p 0xdb6a94940949c89a2948),(111,p 0xdaea94940949c89a2948),(276,p 0xdaaa92940949c89a2948),(166,p 0xbaaa92940949c8962948),(276,p 0x1755325281e294a)] ?_
  decide +kernel

theorem step53241 : Forces 14 118 12 [1,3,0,9,10,0,5,7,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step53242 : Forces 14 118 12 [1,3,11,9,10,0,5,7,0,0,0,6,2] [] Required := by
  refine priced 10001 [(376,p 0x6db6cb4a0524e4c83143988),(422,p 0x6db64a4a0524e4c83143988),(94,p 0x6db5c94a04a4e4473143188),(235,p 0x36caa4a50252722398a),(141,p 0x1b5d5252822398a),(47,p 0x1b55325281e318a),(93,p 0x1b5494a4398c),(47,p 0x16b5894a4318c)] ?_
  decide +kernel

theorem step53243 : Forces 14 118 12 [1,3,0,9,10,11,5,7,0,0,0,6,2] [] Required := by
  refine priced 10002 [(476,p 0x1b6d729281493894984a4a2c518828c2),(953,p 0x6db54a4a04a4e24418820c2),(952,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step135900 : Forces 14 118 14 [1,3,0,9,10,0,5,7,11,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step135901 : Forces 14 118 14 [1,3,13,9,10,0,5,7,11,0,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x1b6ca52452904473143188)] ?_
  decide +kernel

theorem step135902 : Forces 14 118 14 [1,3,0,9,10,13,5,7,11,0,0,6,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step135903 : Forces 14 118 14 [1,3,0,9,10,0,5,7,11,13,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0xd9ab50d5a45ad04c831439882c518828c2),(278,p 0x366ad44c831439882c518828c2)] ?_
  decide +kernel

theorem step135904 : Forces 14 118 14 [1,3,0,9,10,0,5,7,11,0,13,6,2] [] Required := by
  refine collision 3 5 10 12 19 ?_
  decide +kernel

theorem step92687 : Forces 14 118 13 [1,3,0,9,10,0,5,7,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step135900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135901⟩, True.intro⟩, True.intro⟩, step135902⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135903⟩, step135904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53244 : Forces 14 118 12 [1,3,0,9,10,0,5,7,11,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step92687
  decide +kernel

theorem step135905 : Forces 14 118 14 [1,3,0,9,10,0,5,7,0,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step135906 : Forces 14 118 14 [1,3,13,9,10,0,5,7,0,11,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step135907 : Forces 14 118 14 [1,3,0,9,10,13,5,7,0,11,0,6,2] [] Required := by
  refine priced 9999 [(444,p 0x6cd5a8d96940a49c4a4c2c518828c2),(223,p 0x6cd5a8b94940a49c4a4c2c518828c2),(666,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step135908 : Forces 14 118 14 [1,3,0,9,10,0,5,7,13,11,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0xd9ab50d5a45ad04c831439882c518828c2),(278,p 0x366ad44c831439882c518828c2)] ?_
  decide +kernel

theorem step135909 : Forces 14 118 14 [1,3,0,9,10,0,5,7,0,11,13,6,2] [] Required := by
  refine collision 3 5 10 12 19 ?_
  decide +kernel

theorem step92688 : Forces 14 118 13 [1,3,0,9,10,0,5,7,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step135905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135906⟩, True.intro⟩, True.intro⟩, step135907⟩, True.intro⟩, True.intro⟩, step135908⟩, True.intro⟩, step135909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53245 : Forces 14 118 12 [1,3,0,9,10,0,5,7,0,11,0,6,2] [] Required := by
  refine advance 6 8 ?_ step92688
  decide +kernel

theorem step53246 : Forces 14 118 12 [1,3,0,9,10,0,5,7,0,0,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step28860 : Forces 14 118 11 [1,3,0,9,10,0,5,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step53241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53242⟩, True.intro⟩, True.intro⟩, step53243⟩, True.intro⟩, True.intro⟩, step53244⟩, step53245⟩, step53246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28861 : Forces 14 118 11 [1,3,0,9,0,10,5,7,0,0,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x6db54a4a04a4e252622314824418820c2)] ?_
  decide +kernel

theorem step53247 : Forces 14 118 12 [1,3,0,9,0,0,5,7,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step53248 : Forces 14 118 12 [1,3,11,9,0,0,5,7,10,0,0,6,2] [] Required := by
  refine priced 10000 [(714,p 0x36c94a48a52089a2948),(1429,p 0x36a94a48a52089a2948),(714,p 0x36a94a48a5207962948)] ?_
  decide +kernel

theorem step135910 : Forces 14 118 14 [1,3,0,9,11,0,5,7,10,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step135911 : Forces 14 118 14 [1,3,13,9,11,0,5,7,10,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step135912 : Forces 14 118 14 [1,3,0,9,11,13,5,7,10,0,0,6,2] [] Required := by
  refine priced 10003 [(526,p 0x36d9aa48b520528e34518828c2),(527,p 0x36d96a48a520528e2c518828c2)] ?_
  decide +kernel

theorem step135913 : Forces 14 118 14 [1,3,0,9,11,0,5,7,10,13,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0xd9ab50d5a45ad04c831439882c518828c2),(278,p 0x366ad44c831439882c518828c2)] ?_
  decide +kernel

theorem step162442 : Forces 14 118 15 [1,3,0,9,11,0,5,7,10,0,13,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step162443 : Forces 14 118 15 [1,3,14,9,11,0,5,7,10,0,13,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step162444 : Forces 14 118 15 [1,3,0,9,11,14,5,7,10,0,13,6,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step162445 : Forces 14 118 15 [1,3,0,9,11,0,5,7,10,14,13,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step135914 : Forces 14 118 14 [1,3,0,9,11,0,5,7,10,0,13,6,2] [] Required := by
  refine splitGap ?_ step162442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162443⟩, True.intro⟩, True.intro⟩, step162444⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92689 : Forces 14 118 13 [1,3,0,9,11,0,5,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step135910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135911⟩, True.intro⟩, True.intro⟩, step135912⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135913⟩, step135914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53249 : Forces 14 118 12 [1,3,0,9,11,0,5,7,10,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step92689
  decide +kernel

theorem step135915 : Forces 14 118 14 [1,3,0,9,0,11,5,7,10,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step135916 : Forces 14 118 14 [1,3,13,9,0,11,5,7,10,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step135917 : Forces 14 118 14 [1,3,0,9,13,11,5,7,10,0,0,6,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step135918 : Forces 14 118 14 [1,3,0,9,0,11,5,7,10,13,0,6,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step162446 : Forces 14 118 15 [1,3,0,9,0,11,5,7,10,0,13,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step162447 : Forces 14 118 15 [1,3,14,9,0,11,5,7,10,0,13,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step162448 : Forces 14 118 15 [1,3,0,9,14,11,5,7,10,0,13,6,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step162449 : Forces 14 118 15 [1,3,0,9,0,11,5,7,10,14,13,6,2] [] Required := by
  refine collision 5 9 9 12 33 ?_
  decide +kernel

theorem step135919 : Forces 14 118 14 [1,3,0,9,0,11,5,7,10,0,13,6,2] [] Required := by
  refine splitGap ?_ step162446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162447⟩, True.intro⟩, step162448⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162449⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92690 : Forces 14 118 13 [1,3,0,9,0,11,5,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step135915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135916⟩, True.intro⟩, step135917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135918⟩, step135919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53250 : Forces 14 118 12 [1,3,0,9,0,11,5,7,10,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step92690
  decide +kernel

theorem step53251 : Forces 14 118 12 [1,3,0,9,0,0,5,7,10,11,0,6,2] [] Required := by
  refine priced 10001 [(684,p 0x1b356a1ab48b5a09a239482c518828c2),(85,p 0xd9ab50b5a49a239482c518828c2),(257,p 0x6cd5a899e314824418820c2),(256,p 0x6cb5a889e294824418820c2)] ?_
  decide +kernel

theorem step53252 : Forces 14 118 12 [1,3,0,9,0,0,5,7,10,0,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step28862 : Forces 14 118 11 [1,3,0,9,0,0,5,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step53247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53248⟩, True.intro⟩, step53249⟩, step53250⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53251⟩, step53252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53253 : Forces 14 118 12 [1,3,0,9,0,0,5,7,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step53254 : Forces 14 118 12 [1,3,11,9,0,0,5,7,0,10,0,6,2] [] Required := by
  refine priced 10001 [(108,p 0x366ad45ca4a0524e4d11ca40a51852882942),(215,p 0x366ad45ca4a0524e44f18a40a51852882942),(107,p 0x366ad454a4a0524e44f18a40a51852882942),(430,p 0xd9ab51529281293913c62902946),(215,p 0xd9ab51529281293913c52902946),(108,p 0x6cd5a8a94940949c89e2948),(322,p 0x6cb5a8a94940949c89e2948),(323,p 0x6cb5a8a94940949c89a2948)] ?_
  decide +kernel

theorem step135920 : Forces 14 118 14 [1,3,0,9,11,0,5,7,0,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step135921 : Forces 14 118 14 [1,3,13,9,11,0,5,7,0,10,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step135922 : Forces 14 118 14 [1,3,0,9,11,13,5,7,0,10,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8b94940a49c4a4c2c518828c2),(1,p 0x6cd5a8b94940a49c4a4c2c418820c2)] ?_
  decide +kernel

theorem step135923 : Forces 14 118 14 [1,3,0,9,11,0,5,7,13,10,0,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step162450 : Forces 14 118 15 [1,3,0,9,11,0,5,7,0,10,13,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step162451 : Forces 14 118 15 [1,3,14,9,11,0,5,7,0,10,13,6,2] [] Required := by
  refine collision 2 4 9 11 23 ?_
  decide +kernel

theorem step162452 : Forces 14 118 15 [1,3,0,9,11,14,5,7,0,10,13,6,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step162453 : Forces 14 118 15 [1,3,0,9,11,0,5,7,14,10,13,6,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step135924 : Forces 14 118 14 [1,3,0,9,11,0,5,7,0,10,13,6,2] [] Required := by
  refine splitGap ?_ step162450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162451⟩, True.intro⟩, True.intro⟩, step162452⟩, True.intro⟩, True.intro⟩, step162453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92691 : Forces 14 118 13 [1,3,0,9,11,0,5,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step135920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135921⟩, True.intro⟩, True.intro⟩, step135922⟩, True.intro⟩, True.intro⟩, step135923⟩, True.intro⟩, step135924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53255 : Forces 14 118 12 [1,3,0,9,11,0,5,7,0,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step92691
  decide +kernel

theorem step53256 : Forces 14 118 12 [1,3,0,9,0,11,5,7,0,10,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x366ad45ca4a0524e25262239482c418820c2),(1,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step53257 : Forces 14 118 12 [1,3,0,9,0,0,5,7,11,10,0,6,2] [] Required := by
  refine priced 10001 [(684,p 0x1b356a1ab48b5a09a239482c518828c2),(85,p 0xd9ab50b5a49a239482c518828c2),(257,p 0x6cd5a899e314824418820c2),(256,p 0x6cb5a889e294824418820c2)] ?_
  decide +kernel

theorem step135925 : Forces 14 118 14 [1,3,0,9,0,0,5,7,0,10,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step135926 : Forces 14 118 14 [1,3,13,9,0,0,5,7,0,10,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step162454 : Forces 14 118 15 [1,3,0,9,13,0,5,7,0,10,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step162455 : Forces 14 118 15 [1,3,14,9,13,0,5,7,0,10,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step162456 : Forces 14 118 15 [1,3,0,9,13,14,5,7,0,10,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step162457 : Forces 14 118 15 [1,3,0,9,13,0,5,7,14,10,11,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step135927 : Forces 14 118 14 [1,3,0,9,13,0,5,7,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step162454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162455⟩, True.intro⟩, True.intro⟩, step162456⟩, True.intro⟩, True.intro⟩, step162457⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162458 : Forces 14 118 15 [1,3,0,9,0,13,5,7,0,10,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step162459 : Forces 14 118 15 [1,3,14,9,0,13,5,7,0,10,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step162460 : Forces 14 118 15 [1,3,0,9,14,13,5,7,0,10,11,6,2] [] Required := by
  refine collision 4 6 9 12 27 ?_
  decide +kernel

theorem step162461 : Forces 14 118 15 [1,3,0,9,0,13,5,7,14,10,11,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step135928 : Forces 14 118 14 [1,3,0,9,0,13,5,7,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step162458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162459⟩, True.intro⟩, step162460⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162461⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135929 : Forces 14 118 14 [1,3,0,9,0,0,5,7,13,10,11,6,2] [] Required := by
  refine priced 10000 [(798,p 0x9a239482c518828c2),(94,p 0x89e314824418820c2),(235,p 0x89e294824418820c2),(141,p 0x22394a1c318818c2),(47,p 0x1e314a1c318818c2),(93,p 0x1e294a1c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step92692 : Forces 14 118 13 [1,3,0,9,0,0,5,7,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step135925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135926⟩, True.intro⟩, step135927⟩, step135928⟩, True.intro⟩, True.intro⟩, step135929⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53258 : Forces 14 118 12 [1,3,0,9,0,0,5,7,0,10,11,6,2] [] Required := by
  refine advance 6 8 ?_ step92692
  decide +kernel

theorem step28863 : Forces 14 118 11 [1,3,0,9,0,0,5,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step53253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53254⟩, True.intro⟩, step53255⟩, step53256⟩, True.intro⟩, True.intro⟩, step53257⟩, True.intro⟩, step53258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53259 : Forces 14 118 12 [1,3,0,9,0,0,5,7,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step53260 : Forces 14 118 12 [1,3,11,9,0,0,5,7,0,0,10,6,2] [] Required := by
  refine priced 25 [(3,p 0x36a94940949c89e3148),(1,p 0x2ea92940949c79a2948),(1,p 0x2ea92940949c7962948),(1,p 0x55325281e294a)] ?_
  decide +kernel

theorem step135930 : Forces 14 118 14 [1,3,0,9,11,0,5,7,0,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step135931 : Forces 14 118 14 [1,3,13,9,11,0,5,7,0,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step135932 : Forces 14 118 14 [1,3,0,9,11,13,5,7,0,0,10,6,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step135933 : Forces 14 118 14 [1,3,0,9,11,0,5,7,13,0,10,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step162462 : Forces 14 118 15 [1,3,0,9,11,0,5,7,0,13,10,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step162463 : Forces 14 118 15 [1,3,14,9,11,0,5,7,0,13,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step174415 : Forces 14 118 16 [1,3,0,9,11,14,5,7,0,13,10,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step174416 : Forces 14 118 16 [1,3,15,9,11,14,5,7,0,13,10,6,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step174417 : Forces 14 118 16 [1,3,0,9,11,14,5,7,15,13,10,6,2] [] Required := by
  refine collision 3 8 8 13 46 ?_
  decide +kernel

theorem step162464 : Forces 14 118 15 [1,3,0,9,11,14,5,7,0,13,10,6,2] [] Required := by
  refine splitGap ?_ step174415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174417⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174418 : Forces 14 118 16 [1,3,0,9,11,0,5,7,14,13,10,6,2] [15] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step174419 : Forces 14 118 16 [1,3,15,9,11,0,5,7,14,13,10,6,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step174420 : Forces 14 118 16 [1,3,0,9,11,15,5,7,14,13,10,6,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step162465 : Forces 14 118 15 [1,3,0,9,11,0,5,7,14,13,10,6,2] [] Required := by
  refine splitGap ?_ step174418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174419⟩, True.intro⟩, True.intro⟩, step174420⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135934 : Forces 14 118 14 [1,3,0,9,11,0,5,7,0,13,10,6,2] [] Required := by
  refine splitGap ?_ step162462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162463⟩, True.intro⟩, True.intro⟩, step162464⟩, True.intro⟩, True.intro⟩, step162465⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92693 : Forces 14 118 13 [1,3,0,9,11,0,5,7,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step135930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135931⟩, True.intro⟩, True.intro⟩, step135932⟩, True.intro⟩, True.intro⟩, step135933⟩, step135934⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53261 : Forces 14 118 12 [1,3,0,9,11,0,5,7,0,0,10,6,2] [] Required := by
  refine advance 6 8 ?_ step92693
  decide +kernel

theorem step53262 : Forces 14 118 12 [1,3,0,9,0,11,5,7,0,0,10,6,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step53263 : Forces 14 118 12 [1,3,0,9,0,0,5,7,11,0,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step135935 : Forces 14 118 14 [1,3,0,9,0,0,5,7,0,11,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step135936 : Forces 14 118 14 [1,3,13,9,0,0,5,7,0,11,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step162466 : Forces 14 118 15 [1,3,0,9,13,0,5,7,0,11,10,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step162467 : Forces 14 118 15 [1,3,14,9,13,0,5,7,0,11,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step162468 : Forces 14 118 15 [1,3,0,9,13,14,5,7,0,11,10,6,2] [] Required := by
  refine collision 4 6 9 12 27 ?_
  decide +kernel

theorem step162469 : Forces 14 118 15 [1,3,0,9,13,0,5,7,14,11,10,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step135937 : Forces 14 118 14 [1,3,0,9,13,0,5,7,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step162466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162467⟩, True.intro⟩, True.intro⟩, step162468⟩, True.intro⟩, True.intro⟩, step162469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135938 : Forces 14 118 14 [1,3,0,9,0,13,5,7,0,11,10,6,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step135939 : Forces 14 118 14 [1,3,0,9,0,0,5,7,13,11,10,6,2] [] Required := by
  refine priced 10000 [(798,p 0x9a239482c518828c2),(94,p 0x89e314824418820c2),(235,p 0x89e294824418820c2),(141,p 0x22394a1c318818c2),(47,p 0x1e314a1c318818c2),(93,p 0x1e294a1c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step92694 : Forces 14 118 13 [1,3,0,9,0,0,5,7,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step135935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135936⟩, True.intro⟩, step135937⟩, step135938⟩, True.intro⟩, True.intro⟩, step135939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53264 : Forces 14 118 12 [1,3,0,9,0,0,5,7,0,11,10,6,2] [] Required := by
  refine advance 6 8 ?_ step92694
  decide +kernel

theorem step28864 : Forces 14 118 11 [1,3,0,9,0,0,5,7,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step53259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53260⟩, True.intro⟩, step53261⟩, step53262⟩, True.intro⟩, True.intro⟩, step53263⟩, step53264⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15380 : Forces 14 118 10 [1,3,0,9,0,0,5,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step28858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28859⟩, True.intro⟩, step28860⟩, step28861⟩, True.intro⟩, True.intro⟩, step28862⟩, step28863⟩, step28864⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
