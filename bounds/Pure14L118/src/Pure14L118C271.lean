import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28914 : Forces 14 118 11 [1,3,0,0,0,9,5,0,7,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step28915 : Forces 14 118 11 [1,3,10,0,0,9,5,0,7,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step53397 : Forces 14 118 12 [1,3,0,10,0,9,5,0,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step53398 : Forces 14 118 12 [1,3,11,10,0,9,5,0,7,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step92828 : Forces 14 118 13 [1,3,0,10,11,9,5,0,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step92829 : Forces 14 118 13 [1,3,12,10,11,9,5,0,7,0,0,6,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step92830 : Forces 14 118 13 [1,3,0,10,11,9,5,12,7,0,0,6,2] [] Required := by
  refine priced 15 [(1,p 0x6db35491aa40b51c528c3c718838c2)] ?_
  decide +kernel

theorem step92831 : Forces 14 118 13 [1,3,0,10,11,9,5,0,7,12,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step92832 : Forces 14 118 13 [1,3,0,10,11,9,5,0,7,0,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step53399 : Forces 14 118 12 [1,3,0,10,11,9,5,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step92828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92829⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92830⟩, True.intro⟩, step92831⟩, step92832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92833 : Forces 14 118 13 [1,3,0,10,0,9,5,11,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step92834 : Forces 14 118 13 [1,3,12,10,0,9,5,11,7,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step92835 : Forces 14 118 13 [1,3,0,10,12,9,5,11,7,0,0,6,2] [] Required := by
  refine priced 15 [(1,p 0x6db35491aa40b51c528c3c718838c2)] ?_
  decide +kernel

theorem step92836 : Forces 14 118 13 [1,3,0,10,0,9,5,11,7,12,0,6,2] [] Required := by
  refine priced 10000 [(667,p 0x366ad435692239482c518828c2),(444,p 0x366ad42d691e314824418820c2),(222,p 0x1b2d6a1e314824418820c2)] ?_
  decide +kernel

theorem step92837 : Forces 14 118 13 [1,3,0,10,0,9,5,11,7,0,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step53400 : Forces 14 118 12 [1,3,0,10,0,9,5,11,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step92833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92834⟩, True.intro⟩, step92835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92836⟩, step92837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92838 : Forces 14 118 13 [1,3,0,10,0,9,5,0,7,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step136081 : Forces 14 118 14 [1,3,12,10,0,9,5,0,7,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step136082 : Forces 14 118 14 [1,3,12,10,13,9,5,0,7,11,0,6,2] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step136083 : Forces 14 118 14 [1,3,12,10,0,9,5,13,7,11,0,6,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step136084 : Forces 14 118 14 [1,3,12,10,0,9,5,0,7,11,13,6,2] [] Required := by
  refine priced 7 [(1,p 0x54941c4a0c3c72902946)] ?_
  decide +kernel

theorem step92839 : Forces 14 118 13 [1,3,12,10,0,9,5,0,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step136081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136082⟩, True.intro⟩, True.intro⟩, step136083⟩, True.intro⟩, True.intro⟩, step136084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92840 : Forces 14 118 13 [1,3,0,10,12,9,5,0,7,11,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step92841 : Forces 14 118 13 [1,3,0,10,0,9,5,12,7,11,0,6,2] [] Required := by
  refine priced 10000 [(667,p 0x366ad435692239482c518828c2),(444,p 0x366ad42d691e314824418820c2),(222,p 0x1b2d6a1e314824418820c2)] ?_
  decide +kernel

theorem step92842 : Forces 14 118 13 [1,3,0,10,0,9,5,0,7,11,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step53401 : Forces 14 118 12 [1,3,0,10,0,9,5,0,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step92838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92839⟩, True.intro⟩, step92840⟩, True.intro⟩, True.intro⟩, step92841⟩, True.intro⟩, True.intro⟩, step92842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92843 : Forces 14 118 13 [1,3,0,10,0,9,5,0,7,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step92844 : Forces 14 118 13 [1,3,12,10,0,9,5,0,7,0,11,6,2] [] Required := by
  refine priced 3 [(1,p 0xb94a49321071a2948)] ?_
  decide +kernel

theorem step136085 : Forces 14 118 14 [1,3,0,10,12,9,5,0,7,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step136086 : Forces 14 118 14 [1,3,13,10,12,9,5,0,7,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step174454 : Forces 14 118 16 [1,3,0,10,12,9,5,13,7,0,11,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step174455 : Forces 14 118 16 [1,3,15,10,12,9,5,13,7,0,11,6,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step174456 : Forces 14 118 16 [1,3,0,10,12,9,5,13,7,15,11,6,2] [] Required := by
  refine collision 5 9 9 13 34 ?_
  decide +kernel

theorem step162566 : Forces 14 118 15 [1,3,0,10,12,9,5,13,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step174454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174455⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174456⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136087 : Forces 14 118 14 [1,3,0,10,12,9,5,13,7,0,11,6,2] [] Required := by
  refine advance 5 7 ?_ step162566
  decide +kernel

theorem step136088 : Forces 14 118 14 [1,3,0,10,12,9,5,0,7,13,11,6,2] [] Required := by
  refine collision 3 6 8 11 31 ?_
  decide +kernel

theorem step92845 : Forces 14 118 13 [1,3,0,10,12,9,5,0,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step136085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136086⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136087⟩, True.intro⟩, step136088⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92846 : Forces 14 118 13 [1,3,0,10,0,9,5,12,7,0,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step92847 : Forces 14 118 13 [1,3,0,10,0,9,5,0,7,12,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step53402 : Forces 14 118 12 [1,3,0,10,0,9,5,0,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step92843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92844⟩, True.intro⟩, step92845⟩, True.intro⟩, True.intro⟩, step92846⟩, True.intro⟩, step92847⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28916 : Forces 14 118 11 [1,3,0,10,0,9,5,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step53397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53398⟩, True.intro⟩, step53399⟩, True.intro⟩, True.intro⟩, step53400⟩, True.intro⟩, step53401⟩, step53402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53403 : Forces 14 118 12 [1,3,0,0,10,9,5,0,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step53404 : Forces 14 118 12 [1,3,11,0,10,9,5,0,7,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step92848 : Forces 14 118 13 [1,3,0,11,10,9,5,0,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step92849 : Forces 14 118 13 [1,3,12,11,10,9,5,0,7,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step92850 : Forces 14 118 13 [1,3,0,11,10,9,5,12,7,0,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step92851 : Forces 14 118 13 [1,3,0,11,10,9,5,0,7,12,0,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step136089 : Forces 14 118 14 [1,3,0,11,10,9,5,0,7,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step136090 : Forces 14 118 14 [1,3,13,11,10,9,5,0,7,0,12,6,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step136091 : Forces 14 118 14 [1,3,0,11,10,9,5,13,7,0,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step136092 : Forces 14 118 14 [1,3,0,11,10,9,5,0,7,13,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step92852 : Forces 14 118 13 [1,3,0,11,10,9,5,0,7,0,12,6,2] [] Required := by
  refine splitGap ?_ step136089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136090⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136091⟩, True.intro⟩, step136092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53405 : Forces 14 118 12 [1,3,0,11,10,9,5,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step92848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92849⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92850⟩, True.intro⟩, step92851⟩, step92852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53406 : Forces 14 118 12 [1,3,0,0,10,9,5,11,7,0,0,6,2] [] Required := by
  refine priced 10006 [(417,p 0x36d9aa48d520628e294614a2933c718838c2),(1250,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step92853 : Forces 14 118 13 [1,3,0,0,10,9,5,0,7,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step136093 : Forces 14 118 14 [1,3,12,0,10,9,5,0,7,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step136094 : Forces 14 118 14 [1,3,12,13,10,9,5,0,7,11,0,6,2] [] Required := by
  refine priced 10003 [(732,p 0xd9ab50d5a4b94838a4184a0a),(488,p 0x6cb5a84210),(731,p 0xb5ac4210)] ?_
  decide +kernel

theorem step136095 : Forces 14 118 14 [1,3,12,0,10,9,5,13,7,11,0,6,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step136096 : Forces 14 118 14 [1,3,12,0,10,9,5,0,7,11,13,6,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step92854 : Forces 14 118 13 [1,3,12,0,10,9,5,0,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step136093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136094⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136095⟩, True.intro⟩, True.intro⟩, step136096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92855 : Forces 14 118 13 [1,3,0,12,10,9,5,0,7,11,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step92856 : Forces 14 118 13 [1,3,0,0,10,9,5,12,7,11,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step92857 : Forces 14 118 13 [1,3,0,0,10,9,5,0,7,11,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step53407 : Forces 14 118 12 [1,3,0,0,10,9,5,0,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step92853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92854⟩, step92855⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92856⟩, True.intro⟩, True.intro⟩, step92857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53408 : Forces 14 118 12 [1,3,0,0,10,9,5,0,7,0,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step28917 : Forces 14 118 11 [1,3,0,0,10,9,5,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step53403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53404⟩, step53405⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53406⟩, True.intro⟩, step53407⟩, step53408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28918 : Forces 14 118 11 [1,3,0,0,0,9,5,10,7,0,0,6,2] [] Required := by
  refine priced 10002 [(952,p 0x36d96a48a520528e44f24418820c2),(477,p 0xdae52923cb24418820c2),(476,p 0xdaa529234b1c318818c2)] ?_
  decide +kernel

theorem step53409 : Forces 14 118 12 [1,3,0,0,0,9,5,0,7,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step53410 : Forces 14 118 12 [1,3,11,0,0,9,5,0,7,10,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step92858 : Forces 14 118 13 [1,3,0,11,0,9,5,0,7,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step136097 : Forces 14 118 14 [1,3,12,11,0,9,5,0,7,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step136098 : Forces 14 118 14 [1,3,12,11,13,9,5,0,7,10,0,6,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step136099 : Forces 14 118 14 [1,3,12,11,0,9,5,13,7,10,0,6,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step136100 : Forces 14 118 14 [1,3,12,11,0,9,5,0,7,10,13,6,2] [] Required := by
  refine collision 2 4 9 11 23 ?_
  decide +kernel

theorem step92859 : Forces 14 118 13 [1,3,12,11,0,9,5,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step136097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136098⟩, True.intro⟩, True.intro⟩, step136099⟩, True.intro⟩, True.intro⟩, step136100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92860 : Forces 14 118 13 [1,3,0,11,12,9,5,0,7,10,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step92861 : Forces 14 118 13 [1,3,0,11,0,9,5,12,7,10,0,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step92862 : Forces 14 118 13 [1,3,0,11,0,9,5,0,7,10,12,6,2] [] Required := by
  refine priced 10000 [(256,p 0x2a520e25062239482c518828c2),(513,p 0x2a520e25061e39482c518828c2),(257,p 0x2a520e25061e394824418820c2),(256,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step53411 : Forces 14 118 12 [1,3,0,11,0,9,5,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step92858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92859⟩, True.intro⟩, step92860⟩, True.intro⟩, True.intro⟩, step92861⟩, True.intro⟩, True.intro⟩, step92862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92863 : Forces 14 118 13 [1,3,0,0,11,9,5,0,7,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step136101 : Forces 14 118 14 [1,3,12,0,11,9,5,0,7,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step136102 : Forces 14 118 14 [1,3,12,13,11,9,5,0,7,10,0,6,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step136103 : Forces 14 118 14 [1,3,12,0,11,9,5,13,7,10,0,6,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step136104 : Forces 14 118 14 [1,3,12,0,11,9,5,0,7,10,13,6,2] [] Required := by
  refine priced 1 [(1,p 0x84202108)] ?_
  decide +kernel

theorem step92864 : Forces 14 118 13 [1,3,12,0,11,9,5,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step136101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136102⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136103⟩, True.intro⟩, True.intro⟩, step136104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92865 : Forces 14 118 13 [1,3,0,12,11,9,5,0,7,10,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step92866 : Forces 14 118 13 [1,3,0,0,11,9,5,12,7,10,0,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step92867 : Forces 14 118 13 [1,3,0,0,11,9,5,0,7,10,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step53412 : Forces 14 118 12 [1,3,0,0,11,9,5,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step92863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92864⟩, step92865⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92866⟩, True.intro⟩, True.intro⟩, step92867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53413 : Forces 14 118 12 [1,3,0,0,0,9,5,11,7,10,0,6,2] [] Required := by
  refine priced 10002 [(500,p 0xd9ab50d5a45ad04cf34518828c2),(667,p 0x6cd5a85ad23cd24418820c2),(333,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step53414 : Forces 14 118 12 [1,3,0,0,0,9,5,0,7,10,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step28919 : Forces 14 118 11 [1,3,0,0,0,9,5,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step53409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53410⟩, step53411⟩, step53412⟩, True.intro⟩, True.intro⟩, step53413⟩, True.intro⟩, True.intro⟩, step53414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53415 : Forces 14 118 12 [1,3,0,0,0,9,5,0,7,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step53416 : Forces 14 118 12 [1,3,11,0,0,9,5,0,7,0,10,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step92868 : Forces 14 118 13 [1,3,0,11,0,9,5,0,7,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step92869 : Forces 14 118 13 [1,3,12,11,0,9,5,0,7,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step136105 : Forces 14 118 14 [1,3,0,11,12,9,5,0,7,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step136106 : Forces 14 118 14 [1,3,13,11,12,9,5,0,7,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step136107 : Forces 14 118 14 [1,3,0,11,12,9,5,13,7,0,10,6,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step136108 : Forces 14 118 14 [1,3,0,11,12,9,5,0,7,13,10,6,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step92870 : Forces 14 118 13 [1,3,0,11,12,9,5,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step136105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136106⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136107⟩, True.intro⟩, step136108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136109 : Forces 14 118 14 [1,3,0,11,0,9,5,12,7,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step136110 : Forces 14 118 14 [1,3,13,11,0,9,5,12,7,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step136111 : Forces 14 118 14 [1,3,0,11,13,9,5,12,7,0,10,6,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step136112 : Forces 14 118 14 [1,3,0,11,0,9,5,12,7,13,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step92871 : Forces 14 118 13 [1,3,0,11,0,9,5,12,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step136109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136110⟩, True.intro⟩, step136111⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136112⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92872 : Forces 14 118 13 [1,3,0,11,0,9,5,0,7,12,10,6,2] [] Required := by
  refine priced 10000 [(256,p 0x2a520e25062239482c518828c2),(513,p 0x2a520e25061e39482c518828c2),(257,p 0x2a520e25061e394824418820c2),(256,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step53417 : Forces 14 118 12 [1,3,0,11,0,9,5,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step92868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92869⟩, True.intro⟩, step92870⟩, True.intro⟩, True.intro⟩, step92871⟩, True.intro⟩, step92872⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92873 : Forces 14 118 13 [1,3,0,0,11,9,5,0,7,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step92874 : Forces 14 118 13 [1,3,12,0,11,9,5,0,7,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step136113 : Forces 14 118 14 [1,3,0,12,11,9,5,0,7,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step136114 : Forces 14 118 14 [1,3,13,12,11,9,5,0,7,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step136115 : Forces 14 118 14 [1,3,0,12,11,9,5,13,7,0,10,6,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step136116 : Forces 14 118 14 [1,3,0,12,11,9,5,0,7,13,10,6,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step92875 : Forces 14 118 13 [1,3,0,12,11,9,5,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step136113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136115⟩, True.intro⟩, step136116⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92876 : Forces 14 118 13 [1,3,0,0,11,9,5,12,7,0,10,6,2] [] Required := by
  refine priced 3 [(1,p 0xb94a48b1c318818c2)] ?_
  decide +kernel

theorem step92877 : Forces 14 118 13 [1,3,0,0,11,9,5,0,7,12,10,6,2] [] Required := by
  refine priced 6 [(1,p 0x15250710830d24418820c2)] ?_
  decide +kernel

theorem step53418 : Forces 14 118 12 [1,3,0,0,11,9,5,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step92873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92874⟩, step92875⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92876⟩, True.intro⟩, step92877⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53419 : Forces 14 118 12 [1,3,0,0,0,9,5,11,7,0,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step53420 : Forces 14 118 12 [1,3,0,0,0,9,5,0,7,11,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step28920 : Forces 14 118 11 [1,3,0,0,0,9,5,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step53415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53416⟩, step53417⟩, step53418⟩, True.intro⟩, True.intro⟩, step53419⟩, True.intro⟩, step53420⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15390 : Forces 14 118 10 [1,3,0,0,0,9,5,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step28914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28915⟩, step28916⟩, step28917⟩, True.intro⟩, True.intro⟩, step28918⟩, True.intro⟩, step28919⟩, step28920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28921 : Forces 14 118 11 [1,3,0,0,0,0,5,9,7,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a39344f34518828c2),(2,p 0x6db294914a4113cd24418820c2),(2,p 0xd94a50f3491c318818c2)] ?_
  decide +kernel

theorem step28922 : Forces 14 118 11 [1,3,10,0,0,0,5,9,7,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step53421 : Forces 14 118 12 [1,3,0,10,0,0,5,9,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step53422 : Forces 14 118 12 [1,3,11,10,0,0,5,9,7,0,0,6,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step53423 : Forces 14 118 12 [1,3,0,10,11,0,5,9,7,0,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step53424 : Forces 14 118 12 [1,3,0,10,0,11,5,9,7,0,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step53425 : Forces 14 118 12 [1,3,0,10,0,0,5,9,7,11,0,6,2] [] Required := by
  refine priced 10001 [(684,p 0x1b356a1ab48b5a09a239482c518828c2),(85,p 0xd9ab50b5a49a239482c518828c2),(257,p 0x6cd5a899e314824418820c2),(256,p 0x6cb5a889e294824418820c2)] ?_
  decide +kernel

theorem step92878 : Forces 14 118 13 [1,3,0,10,0,0,5,9,7,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step92879 : Forces 14 118 13 [1,3,12,10,0,0,5,9,7,0,11,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step136117 : Forces 14 118 14 [1,3,0,10,12,0,5,9,7,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step136118 : Forces 14 118 14 [1,3,13,10,12,0,5,9,7,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step174457 : Forces 14 118 16 [1,3,0,10,12,13,5,9,7,0,11,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step174458 : Forces 14 118 16 [1,3,15,10,12,13,5,9,7,0,11,6,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step174459 : Forces 14 118 16 [1,3,0,10,12,13,5,9,7,15,11,6,2] [] Required := by
  refine collision 5 9 9 13 34 ?_
  decide +kernel

theorem step162567 : Forces 14 118 15 [1,3,0,10,12,13,5,9,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step174457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174458⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174459⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136119 : Forces 14 118 14 [1,3,0,10,12,13,5,9,7,0,11,6,2] [] Required := by
  refine advance 6 8 ?_ step162567
  decide +kernel

theorem step136120 : Forces 14 118 14 [1,3,0,10,12,0,5,9,7,13,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step92880 : Forces 14 118 13 [1,3,0,10,12,0,5,9,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step136117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136118⟩, True.intro⟩, True.intro⟩, step136119⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136120⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92881 : Forces 14 118 13 [1,3,0,10,0,12,5,9,7,0,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step92882 : Forces 14 118 13 [1,3,0,10,0,0,5,9,7,12,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step53426 : Forces 14 118 12 [1,3,0,10,0,0,5,9,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step92878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92879⟩, True.intro⟩, step92880⟩, step92881⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92882⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28923 : Forces 14 118 11 [1,3,0,10,0,0,5,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step53421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53422⟩, True.intro⟩, step53423⟩, step53424⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53425⟩, step53426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53427 : Forces 14 118 12 [1,3,0,0,10,0,5,9,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step53428 : Forces 14 118 12 [1,3,11,0,10,0,5,9,7,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step53429 : Forces 14 118 12 [1,3,0,11,10,0,5,9,7,0,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step53430 : Forces 14 118 12 [1,3,0,0,10,11,5,9,7,0,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step53431 : Forces 14 118 12 [1,3,0,0,10,0,5,9,7,11,0,6,2] [] Required := by
  refine priced 10003 [(526,p 0x366ad4356918b40b59ca92628f2c518828c2),(527,p 0xd9ab50b5a4990628d2c518828c2),(526,p 0x18c6)] ?_
  decide +kernel

theorem step92883 : Forces 14 118 13 [1,3,0,0,10,0,5,9,7,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step92884 : Forces 14 118 13 [1,3,12,0,10,0,5,9,7,0,11,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step136121 : Forces 14 118 14 [1,3,0,12,10,0,5,9,7,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step136122 : Forces 14 118 14 [1,3,13,12,10,0,5,9,7,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step136123 : Forces 14 118 14 [1,3,0,12,10,13,5,9,7,0,11,6,2] [] Required := by
  refine priced 9999 [(833,p 0xd9aa48b520528e2c518828c2),(834,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step136124 : Forces 14 118 14 [1,3,0,12,10,0,5,9,7,13,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step92885 : Forces 14 118 13 [1,3,0,12,10,0,5,9,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step136121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136122⟩, True.intro⟩, True.intro⟩, step136123⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136124⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92886 : Forces 14 118 13 [1,3,0,0,10,12,5,9,7,0,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step92887 : Forces 14 118 13 [1,3,0,0,10,0,5,9,7,12,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step53432 : Forces 14 118 12 [1,3,0,0,10,0,5,9,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step92883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92884⟩, step92885⟩, True.intro⟩, step92886⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92887⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28924 : Forces 14 118 11 [1,3,0,0,10,0,5,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step53427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53428⟩, step53429⟩, True.intro⟩, step53430⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53431⟩, step53432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28925 : Forces 14 118 11 [1,3,0,0,0,10,5,9,7,0,0,6,2] [] Required := by
  refine priced 10002 [(952,p 0x36d96a48a520528e44f24418820c2),(477,p 0xdae52923cb24418820c2),(476,p 0xdaa529234b1c318818c2)] ?_
  decide +kernel

theorem step28926 : Forces 14 118 11 [1,3,0,0,0,0,5,9,7,10,0,6,2] [] Required := by
  refine priced 10000 [(417,p 0x366ad4356916b4154cf2c518828c2),(416,p 0x366ad4356916b41344d2c518828c2),(417,p 0xd96b5113cb24418820c2)] ?_
  decide +kernel

theorem step28927 : Forces 14 118 11 [1,3,0,0,0,0,5,9,7,0,10,6,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step15391 : Forces 14 118 10 [1,3,0,0,0,0,5,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step28921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28922⟩, step28923⟩, step28924⟩, step28925⟩, True.intro⟩, True.intro⟩, True.intro⟩, step28926⟩, step28927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28928 : Forces 14 118 11 [1,3,0,0,0,0,5,0,7,9,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b94839344f34518828c2),(2,p 0x6cd5a8a9283913cd24418820c2),(2,p 0xd5ac990838f3491c318818c2)] ?_
  decide +kernel

theorem step53433 : Forces 14 118 12 [1,3,10,0,0,0,5,0,7,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c9a278c41852082902),(2,p 0x366ad454941c89e68841842082102),(2,p 0x6ad64c841c79a2108)] ?_
  decide +kernel

theorem step53434 : Forces 14 118 12 [1,3,10,11,0,0,5,0,7,9,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4cf18a40a51852882942),(1,p 0x21081e294a)] ?_
  decide +kernel

theorem step92888 : Forces 14 118 13 [1,3,10,0,11,0,5,0,7,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step92889 : Forces 14 118 13 [1,3,10,12,11,0,5,0,7,9,0,6,2] [] Required := by
  refine priced 9997 [(588,p 0x6cd5a86ad254a41c99062873103186),(588,p 0x366ad431692a520e4473143188),(589,p 0x8420318c)] ?_
  decide +kernel

theorem step92890 : Forces 14 118 13 [1,3,10,0,11,12,5,0,7,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step92891 : Forces 14 118 13 [1,3,10,0,11,0,5,12,7,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad24c831468a41852082902),(1,p 0x16b5873182108)] ?_
  decide +kernel

theorem step92892 : Forces 14 118 13 [1,3,10,0,11,0,5,0,7,9,12,6,2] [] Required := by
  refine priced 10003 [(426,p 0x2a520e44731468a41852082902),(851,p 0x2a520e44731458a41842082102),(1063,p 0x42103c63142108)] ?_
  decide +kernel

theorem step53435 : Forces 14 118 12 [1,3,10,0,11,0,5,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step92888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92889⟩, True.intro⟩, step92890⟩, True.intro⟩, step92891⟩, True.intro⟩, True.intro⟩, step92892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53436 : Forces 14 118 12 [1,3,10,0,0,11,5,0,7,9,0,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step53437 : Forces 14 118 12 [1,3,10,0,0,0,5,11,7,9,0,6,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step53438 : Forces 14 118 12 [1,3,10,0,0,0,5,0,7,9,11,6,2] [] Required := by
  refine priced 10001 [(376,p 0x5ca41c9a278a41852082902),(422,p 0x54a41c9a278a41852082902),(94,p 0x4c941c89e68841842082102),(235,p 0x4c941c89e58841842082102),(141,p 0x4c841c89e2108),(47,p 0x4c841c79a2108),(93,p 0x84207962108),(47,p 0x318c)] ?_
  decide +kernel

theorem step28929 : Forces 14 118 11 [1,3,10,0,0,0,5,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step53433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step53434⟩, step53435⟩, step53436⟩, True.intro⟩, step53437⟩, True.intro⟩, True.intro⟩, step53438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28930 : Forces 14 118 11 [1,3,0,10,0,0,5,0,7,9,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a86ad254a41c99e39482c518828c2),(1,p 0x6cd5a85ad254a41c99e39482c418820c2)] ?_
  decide +kernel

theorem step53439 : Forces 14 118 12 [1,3,0,0,10,0,5,0,7,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step92893 : Forces 14 118 13 [1,3,11,0,10,0,5,0,7,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step92894 : Forces 14 118 13 [1,3,11,12,10,0,5,0,7,9,0,6,2] [] Required := by
  refine priced 9997 [(588,p 0x6cd5a86ad254a41c99062873103186),(588,p 0x366ad431692a520e4473143188),(589,p 0x8420318c)] ?_
  decide +kernel

theorem step136125 : Forces 14 118 14 [1,3,11,0,10,12,5,0,7,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step136126 : Forces 14 118 14 [1,3,11,13,10,12,5,0,7,9,0,6,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step136127 : Forces 14 118 14 [1,3,11,0,10,12,5,13,7,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac2108)] ?_
  decide +kernel

theorem step136128 : Forces 14 118 14 [1,3,11,0,10,12,5,0,7,9,13,6,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step92895 : Forces 14 118 13 [1,3,11,0,10,12,5,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step136125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136126⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136127⟩, True.intro⟩, True.intro⟩, step136128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92896 : Forces 14 118 13 [1,3,11,0,10,0,5,12,7,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad24c831468a41852082902),(1,p 0x16b5873182108)] ?_
  decide +kernel

theorem step92897 : Forces 14 118 13 [1,3,11,0,10,0,5,0,7,9,12,6,2] [] Required := by
  refine priced 10003 [(426,p 0x2a520e44731468a41852082902),(851,p 0x2a520e44731458a41842082102),(1063,p 0x42103c63142108)] ?_
  decide +kernel

theorem step53440 : Forces 14 118 12 [1,3,11,0,10,0,5,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step92893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92894⟩, True.intro⟩, step92895⟩, True.intro⟩, step92896⟩, True.intro⟩, True.intro⟩, step92897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53441 : Forces 14 118 12 [1,3,0,11,10,0,5,0,7,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step53442 : Forces 14 118 12 [1,3,0,0,10,11,5,0,7,9,0,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step53443 : Forces 14 118 12 [1,3,0,0,10,0,5,11,7,9,0,6,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step53444 : Forces 14 118 12 [1,3,0,0,10,0,5,0,7,9,11,6,2] [] Required := by
  refine priced 10000 [(833,p 0x54a41c890628f2c518828c2),(834,p 0x4c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step28931 : Forces 14 118 11 [1,3,0,0,10,0,5,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step53439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53440⟩, step53441⟩, True.intro⟩, step53442⟩, True.intro⟩, step53443⟩, True.intro⟩, True.intro⟩, step53444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53445 : Forces 14 118 12 [1,3,0,0,0,10,5,0,7,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step53446 : Forces 14 118 12 [1,3,11,0,0,10,5,0,7,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step53447 : Forces 14 118 12 [1,3,0,11,0,10,5,0,7,9,0,6,2] [] Required := by
  refine priced 10003 [(385,p 0x366ad435692a520e29062239482c518828c2),(577,p 0x366ad435692a520e25061e39482c518828c2),(192,p 0x366ad42d692a520e25061e314824418820c2)] ?_
  decide +kernel

theorem step92898 : Forces 14 118 13 [1,3,0,0,11,10,5,0,7,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step92899 : Forces 14 118 13 [1,3,12,0,11,10,5,0,7,9,0,6,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step92900 : Forces 14 118 13 [1,3,0,12,11,10,5,0,7,9,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step92901 : Forces 14 118 13 [1,3,0,0,11,10,5,12,7,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step92902 : Forces 14 118 13 [1,3,0,0,11,10,5,0,7,9,12,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step53448 : Forces 14 118 12 [1,3,0,0,11,10,5,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step92898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92899⟩, step92900⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92901⟩, True.intro⟩, True.intro⟩, step92902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53449 : Forces 14 118 12 [1,3,0,0,0,10,5,11,7,9,0,6,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step53450 : Forces 14 118 12 [1,3,0,0,0,10,5,0,7,9,11,6,2] [] Required := by
  refine priced 10001 [(376,p 0x5ca41c4a0c44f2c518828c2),(422,p 0x54a41c4a0c44f2c518828c2),(94,p 0x4c941c420c3cd24418820c2),(235,p 0x4c941c420c3cb24418820c2),(141,p 0x4c841c420c3c91c318818c2),(47,p 0x26420e3491c318818c2),(93,p 0x42102c91c318818c2)] ?_
  decide +kernel

theorem step28932 : Forces 14 118 11 [1,3,0,0,0,10,5,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step53445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53446⟩, step53447⟩, step53448⟩, True.intro⟩, True.intro⟩, step53449⟩, True.intro⟩, True.intro⟩, step53450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28933 : Forces 14 118 11 [1,3,0,0,0,0,5,10,7,9,0,6,2] [] Required := by
  refine priced 10000 [(417,p 0x366ad4356916b4154cf2c518828c2),(416,p 0x366ad4356916b41344d2c518828c2),(417,p 0xd96b5113cb24418820c2)] ?_
  decide +kernel

theorem step28934 : Forces 14 118 11 [1,3,0,0,0,0,5,0,7,9,10,6,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step15392 : Forces 14 118 10 [1,3,0,0,0,0,5,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step28928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28929⟩, step28930⟩, step28931⟩, step28932⟩, True.intro⟩, step28933⟩, True.intro⟩, True.intro⟩, step28934⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
