import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28900 : Forces 14 118 11 [1,3,0,9,0,0,5,0,7,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step28901 : Forces 14 118 11 [1,3,10,9,0,0,5,0,7,0,0,6,2] [] Required := by
  refine priced 10000 [(1429,p 0xdae52924c941c79e2948),(1428,p 0xdaa52924c841c79a2948)] ?_
  decide +kernel

theorem step53337 : Forces 14 118 12 [1,3,0,9,10,0,5,0,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step53338 : Forces 14 118 12 [1,3,11,9,10,0,5,0,7,0,0,6,2] [] Required := by
  refine priced 10001 [(714,p 0x6db35492a520e4c83143988),(715,p 0x36c94a493250722398a)] ?_
  decide +kernel

theorem step92718 : Forces 14 118 13 [1,3,0,9,10,11,5,0,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step92719 : Forces 14 118 13 [1,3,12,9,10,11,5,0,7,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step92720 : Forces 14 118 13 [1,3,0,9,10,11,5,12,7,0,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step92721 : Forces 14 118 13 [1,3,0,9,10,11,5,0,7,12,0,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step136043 : Forces 14 118 14 [1,3,0,9,10,11,5,0,7,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step136044 : Forces 14 118 14 [1,3,13,9,10,11,5,0,7,0,12,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step136045 : Forces 14 118 14 [1,3,0,9,10,11,5,13,7,0,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step136046 : Forces 14 118 14 [1,3,0,9,10,11,5,0,7,13,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step92722 : Forces 14 118 13 [1,3,0,9,10,11,5,0,7,0,12,6,2] [] Required := by
  refine splitGap ?_ step136043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136045⟩, True.intro⟩, step136046⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53339 : Forces 14 118 12 [1,3,0,9,10,11,5,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step92718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92719⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92720⟩, True.intro⟩, step92721⟩, step92722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92723 : Forces 14 118 13 [1,3,0,9,10,0,5,11,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step92724 : Forces 14 118 13 [1,3,12,9,10,0,5,11,7,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step92725 : Forces 14 118 13 [1,3,0,9,10,12,5,11,7,0,0,6,2] [] Required := by
  refine priced 10003 [(526,p 0x36d9aa48b520528e34518828c2),(527,p 0x36d96a48a520528e2c518828c2)] ?_
  decide +kernel

theorem step92726 : Forces 14 118 13 [1,3,0,9,10,0,5,11,7,12,0,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step92727 : Forces 14 118 13 [1,3,0,9,10,0,5,11,7,0,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step53340 : Forces 14 118 12 [1,3,0,9,10,0,5,11,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step92723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92724⟩, True.intro⟩, True.intro⟩, step92725⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92726⟩, step92727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53341 : Forces 14 118 12 [1,3,0,9,10,0,5,0,7,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step53342 : Forces 14 118 12 [1,3,0,9,10,0,5,0,7,0,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step28902 : Forces 14 118 11 [1,3,0,9,10,0,5,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step53337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53338⟩, True.intro⟩, True.intro⟩, step53339⟩, True.intro⟩, step53340⟩, True.intro⟩, step53341⟩, step53342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53343 : Forces 14 118 12 [1,3,0,9,0,10,5,0,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step53344 : Forces 14 118 12 [1,3,11,9,0,10,5,0,7,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step92728 : Forces 14 118 13 [1,3,0,9,11,10,5,0,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step92729 : Forces 14 118 13 [1,3,12,9,11,10,5,0,7,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step92730 : Forces 14 118 13 [1,3,0,9,11,10,5,12,7,0,0,6,2] [] Required := by
  refine priced 15 [(1,p 0x6db35491aa40b51c528c3c718838c2)] ?_
  decide +kernel

theorem step92731 : Forces 14 118 13 [1,3,0,9,11,10,5,0,7,12,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step92732 : Forces 14 118 13 [1,3,0,9,11,10,5,0,7,0,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step53345 : Forces 14 118 12 [1,3,0,9,11,10,5,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step92728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92730⟩, True.intro⟩, step92731⟩, step92732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92733 : Forces 14 118 13 [1,3,0,9,0,10,5,11,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step92734 : Forces 14 118 13 [1,3,12,9,0,10,5,11,7,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step136047 : Forces 14 118 14 [1,3,0,9,12,10,5,11,7,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step136048 : Forces 14 118 14 [1,3,13,9,12,10,5,11,7,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step136049 : Forces 14 118 14 [1,3,0,9,12,10,5,11,7,13,0,6,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step136050 : Forces 14 118 14 [1,3,0,9,12,10,5,11,7,0,13,6,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step92735 : Forces 14 118 13 [1,3,0,9,12,10,5,11,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step136047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136048⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136049⟩, step136050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92736 : Forces 14 118 13 [1,3,0,9,0,10,5,11,7,12,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x366ad42d692239482c418820c2),(1,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step92737 : Forces 14 118 13 [1,3,0,9,0,10,5,11,7,0,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step53346 : Forces 14 118 12 [1,3,0,9,0,10,5,11,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step92733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92734⟩, True.intro⟩, step92735⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92736⟩, step92737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92738 : Forces 14 118 13 [1,3,0,9,0,10,5,0,7,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step92739 : Forces 14 118 13 [1,3,12,9,0,10,5,0,7,11,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step92740 : Forces 14 118 13 [1,3,0,9,12,10,5,0,7,11,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step92741 : Forces 14 118 13 [1,3,0,9,0,10,5,12,7,11,0,6,2] [] Required := by
  refine priced 10000 [(667,p 0x366ad435692239482c518828c2),(444,p 0x366ad42d691e314824418820c2),(222,p 0x1b2d6a1e314824418820c2)] ?_
  decide +kernel

theorem step92742 : Forces 14 118 13 [1,3,0,9,0,10,5,0,7,11,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step53347 : Forces 14 118 12 [1,3,0,9,0,10,5,0,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step92738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92739⟩, True.intro⟩, step92740⟩, True.intro⟩, True.intro⟩, step92741⟩, True.intro⟩, True.intro⟩, step92742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92743 : Forces 14 118 13 [1,3,0,9,0,10,5,0,7,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step92744 : Forces 14 118 13 [1,3,12,9,0,10,5,0,7,0,11,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step136051 : Forces 14 118 14 [1,3,0,9,12,10,5,0,7,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step136052 : Forces 14 118 14 [1,3,13,9,12,10,5,0,7,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step162561 : Forces 14 118 15 [1,3,0,9,12,10,5,13,7,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step162562 : Forces 14 118 15 [1,3,14,9,12,10,5,13,7,0,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step162563 : Forces 14 118 15 [1,3,0,9,12,10,5,13,7,14,11,6,2] [] Required := by
  refine collision 3 6 9 12 31 ?_
  decide +kernel

theorem step136053 : Forces 14 118 14 [1,3,0,9,12,10,5,13,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step162561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162562⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162563⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136054 : Forces 14 118 14 [1,3,0,9,12,10,5,0,7,13,11,6,2] [] Required := by
  refine collision 3 6 8 11 31 ?_
  decide +kernel

theorem step92745 : Forces 14 118 13 [1,3,0,9,12,10,5,0,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step136051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136052⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136053⟩, True.intro⟩, step136054⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92746 : Forces 14 118 13 [1,3,0,9,0,10,5,12,7,0,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step92747 : Forces 14 118 13 [1,3,0,9,0,10,5,0,7,12,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step53348 : Forces 14 118 12 [1,3,0,9,0,10,5,0,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step92743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92744⟩, True.intro⟩, step92745⟩, True.intro⟩, True.intro⟩, step92746⟩, True.intro⟩, step92747⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28903 : Forces 14 118 11 [1,3,0,9,0,10,5,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step53343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53344⟩, True.intro⟩, step53345⟩, True.intro⟩, True.intro⟩, step53346⟩, True.intro⟩, step53347⟩, step53348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53349 : Forces 14 118 12 [1,3,0,9,0,0,5,10,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step53350 : Forces 14 118 12 [1,3,11,9,0,0,5,10,7,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step92748 : Forces 14 118 13 [1,3,0,9,11,0,5,10,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step92749 : Forces 14 118 13 [1,3,12,9,11,0,5,10,7,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step92750 : Forces 14 118 13 [1,3,0,9,11,12,5,10,7,0,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step92751 : Forces 14 118 13 [1,3,0,9,11,0,5,10,7,12,0,6,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a45ad04c831441882c518828c2),(123,p 0x6cd5a85ad24c831439882c518828c2),(247,p 0x6cd5a85ad244731431882c518828c2)] ?_
  decide +kernel

theorem step92752 : Forces 14 118 13 [1,3,0,9,11,0,5,10,7,0,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step53351 : Forces 14 118 12 [1,3,0,9,11,0,5,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step92748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92749⟩, True.intro⟩, True.intro⟩, step92750⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92751⟩, step92752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92753 : Forces 14 118 13 [1,3,0,9,0,11,5,10,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step92754 : Forces 14 118 13 [1,3,12,9,0,11,5,10,7,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step136055 : Forces 14 118 14 [1,3,0,9,12,11,5,10,7,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step136056 : Forces 14 118 14 [1,3,13,9,12,11,5,10,7,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step136057 : Forces 14 118 14 [1,3,0,9,12,11,5,10,7,13,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step136058 : Forces 14 118 14 [1,3,0,9,12,11,5,10,7,0,13,6,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step92755 : Forces 14 118 13 [1,3,0,9,12,11,5,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step136055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136056⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136057⟩, step136058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92756 : Forces 14 118 13 [1,3,0,9,0,11,5,10,7,12,0,6,2] [] Required := by
  refine priced 10000 [(667,p 0x366ad435692239482c518828c2),(444,p 0x366ad42d691e314824418820c2),(222,p 0x1b2d6a1e314824418820c2)] ?_
  decide +kernel

theorem step136059 : Forces 14 118 14 [1,3,0,9,0,11,5,10,7,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step136060 : Forces 14 118 14 [1,3,13,9,0,11,5,10,7,0,12,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step136061 : Forces 14 118 14 [1,3,0,9,13,11,5,10,7,0,12,6,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step136062 : Forces 14 118 14 [1,3,0,9,0,11,5,10,7,13,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step92757 : Forces 14 118 13 [1,3,0,9,0,11,5,10,7,0,12,6,2] [] Required := by
  refine splitGap ?_ step136059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136060⟩, True.intro⟩, step136061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136062⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53352 : Forces 14 118 12 [1,3,0,9,0,11,5,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step92753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92754⟩, True.intro⟩, step92755⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92756⟩, step92757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53353 : Forces 14 118 12 [1,3,0,9,0,0,5,10,7,11,0,6,2] [] Required := by
  refine priced 10001 [(684,p 0x1b356a1ab48b5a09a239482c518828c2),(85,p 0xd9ab50b5a49a239482c518828c2),(257,p 0x6cd5a899e314824418820c2),(256,p 0x6cb5a889e294824418820c2)] ?_
  decide +kernel

theorem step53354 : Forces 14 118 12 [1,3,0,9,0,0,5,10,7,0,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step28904 : Forces 14 118 11 [1,3,0,9,0,0,5,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step53349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53350⟩, True.intro⟩, step53351⟩, step53352⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53353⟩, step53354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28905 : Forces 14 118 11 [1,3,0,9,0,0,5,0,7,10,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a86ad254a41c99e39482c518828c2),(1,p 0x6cd5a85ad254a41c99e39482c418820c2)] ?_
  decide +kernel

theorem step53355 : Forces 14 118 12 [1,3,0,9,0,0,5,0,7,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step53356 : Forces 14 118 12 [1,3,11,9,0,0,5,0,7,0,10,6,2] [] Required := by
  refine priced 10 [(1,p 0x2e52924c941c79e2948),(1,p 0x2e52924c841c79e2948),(1,p 0x2e52924c841c7962948)] ?_
  decide +kernel

theorem step92758 : Forces 14 118 13 [1,3,0,9,11,0,5,0,7,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step92759 : Forces 14 118 13 [1,3,12,9,11,0,5,0,7,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step136063 : Forces 14 118 14 [1,3,0,9,11,12,5,0,7,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step136064 : Forces 14 118 14 [1,3,13,9,11,12,5,0,7,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step136065 : Forces 14 118 14 [1,3,0,9,11,12,5,13,7,0,10,6,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step136066 : Forces 14 118 14 [1,3,0,9,11,12,5,0,7,13,10,6,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step92760 : Forces 14 118 13 [1,3,0,9,11,12,5,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step136063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136064⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136065⟩, True.intro⟩, step136066⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136067 : Forces 14 118 14 [1,3,0,9,11,0,5,12,7,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step136068 : Forces 14 118 14 [1,3,13,9,11,0,5,12,7,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step136069 : Forces 14 118 14 [1,3,0,9,11,13,5,12,7,0,10,6,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step136070 : Forces 14 118 14 [1,3,0,9,11,0,5,12,7,13,10,6,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step92761 : Forces 14 118 13 [1,3,0,9,11,0,5,12,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step136067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136068⟩, True.intro⟩, True.intro⟩, step136069⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136070⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92762 : Forces 14 118 13 [1,3,0,9,11,0,5,0,7,12,10,6,2] [] Required := by
  refine priced 9999 [(833,p 0x2e520e4c831439882c518828c2),(278,p 0x2a4a0e44731439882c518828c2)] ?_
  decide +kernel

theorem step53357 : Forces 14 118 12 [1,3,0,9,11,0,5,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step92758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92759⟩, True.intro⟩, True.intro⟩, step92760⟩, True.intro⟩, step92761⟩, True.intro⟩, step92762⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53358 : Forces 14 118 12 [1,3,0,9,0,11,5,0,7,0,10,6,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step53359 : Forces 14 118 12 [1,3,0,9,0,0,5,11,7,0,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step53360 : Forces 14 118 12 [1,3,0,9,0,0,5,0,7,11,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step28906 : Forces 14 118 11 [1,3,0,9,0,0,5,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step53355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53356⟩, True.intro⟩, step53357⟩, step53358⟩, True.intro⟩, step53359⟩, True.intro⟩, step53360⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15388 : Forces 14 118 10 [1,3,0,9,0,0,5,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step28900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28901⟩, True.intro⟩, step28902⟩, step28903⟩, True.intro⟩, step28904⟩, True.intro⟩, step28905⟩, step28906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28907 : Forces 14 118 11 [1,3,0,0,9,0,5,0,7,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step53361 : Forces 14 118 12 [1,3,10,0,9,0,5,0,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step53362 : Forces 14 118 12 [1,3,10,11,9,0,5,0,7,0,0,6,2] [] Required := by
  refine priced 10001 [(714,p 0x6db35492a520e4c83143988),(715,p 0x36c94a493250722398a)] ?_
  decide +kernel

theorem step92763 : Forces 14 118 13 [1,3,10,0,9,11,5,0,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step92764 : Forces 14 118 13 [1,3,10,12,9,11,5,0,7,0,0,6,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step92765 : Forces 14 118 13 [1,3,10,0,9,11,5,12,7,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5ca5282108)] ?_
  decide +kernel

theorem step174446 : Forces 14 118 16 [1,3,10,0,9,11,5,0,7,12,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step174447 : Forces 14 118 16 [1,3,10,15,9,11,5,0,7,12,0,6,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step174448 : Forces 14 118 16 [1,3,10,0,9,11,5,15,7,12,0,6,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step185102 : Forces 14 118 18 [1,3,10,0,9,11,5,0,7,12,15,6,2] [17] Required := by
  refine priced 58 [(4,p 0x17290712830841478c41852082902),(2,p 0xa92838841868841842082102),(2,p 0x4c841c2108)] ?_
  decide +kernel

theorem step185103 : Forces 14 118 18 [1,3,10,17,9,11,5,0,7,12,15,6,2] [] Required := by
  refine collision 2 4 9 11 27 ?_
  decide +kernel

theorem step185104 : Forces 14 118 18 [1,3,10,0,9,11,5,17,7,12,15,6,2] [] Required := by
  refine collision 5 8 9 12 33 ?_
  decide +kernel

theorem step181197 : Forces 14 118 17 [1,3,10,0,9,11,5,0,7,12,15,6,2] [] Required := by
  refine splitGap ?_ step185102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185103⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185104⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174449 : Forces 14 118 16 [1,3,10,0,9,11,5,0,7,12,15,6,2] [] Required := by
  refine advance 5 7 ?_ step181197
  decide +kernel

theorem step162564 : Forces 14 118 15 [1,3,10,0,9,11,5,0,7,12,0,6,2] [] Required := by
  refine splitGap ?_ step174446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174447⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174448⟩, True.intro⟩, True.intro⟩, step174449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136071 : Forces 14 118 14 [1,3,10,0,9,11,5,0,7,12,0,6,2] [] Required := by
  refine advance 0 3 ?_ step162564
  decide +kernel

theorem step92766 : Forces 14 118 13 [1,3,10,0,9,11,5,0,7,12,0,6,2] [] Required := by
  refine advance 1 3 ?_ step136071
  decide +kernel

theorem step92767 : Forces 14 118 13 [1,3,10,0,9,11,5,0,7,0,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step53363 : Forces 14 118 12 [1,3,10,0,9,11,5,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step92763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92764⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92765⟩, True.intro⟩, step92766⟩, step92767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92768 : Forces 14 118 13 [1,3,10,0,9,0,5,11,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step92769 : Forces 14 118 13 [1,3,10,12,9,0,5,11,7,0,0,6,2] [] Required := by
  refine priced 10000 [(189,p 0x36d9aa48a520528e4c83143988),(377,p 0x36d98a48a520528e4c83143988),(189,p 0x36d98a48a520528e4c73143988),(94,p 0x6db294922398a),(283,p 0x6d9294922398a),(283,p 0x6d929491e398a),(94,p 0x6d729491e398a)] ?_
  decide +kernel

theorem step92770 : Forces 14 118 13 [1,3,10,0,9,12,5,11,7,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5ca5282108)] ?_
  decide +kernel

theorem step92771 : Forces 14 118 13 [1,3,10,0,9,0,5,11,7,12,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b5863182108)] ?_
  decide +kernel

theorem step92772 : Forces 14 118 13 [1,3,10,0,9,0,5,11,7,0,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step53364 : Forces 14 118 12 [1,3,10,0,9,0,5,11,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step92768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92769⟩, True.intro⟩, step92770⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92771⟩, step92772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92773 : Forces 14 118 13 [1,3,10,0,9,0,5,0,7,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step92774 : Forces 14 118 13 [1,3,10,12,9,0,5,0,7,11,0,6,2] [] Required := by
  refine priced 9999 [(189,p 0x366ad435692a520e4c83143988),(377,p 0x366ad431692a520e4c83143988),(189,p 0x366ad431692a520e4c73143988),(94,p 0xd9ab513250722398a),(283,p 0xd98b513250722398a),(283,p 0xd98b51325071e398a),(94,p 0xd96b51325071e398a)] ?_
  decide +kernel

theorem step174450 : Forces 14 118 16 [1,3,10,0,9,12,5,0,7,11,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step174451 : Forces 14 118 16 [1,3,10,15,9,12,5,0,7,11,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step181198 : Forces 14 118 17 [1,3,10,0,9,12,5,15,7,11,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181199 : Forces 14 118 17 [1,3,10,16,9,12,5,15,7,11,0,6,2] [] Required := by
  refine collision 1 5 6 10 38 ?_
  decide +kernel

theorem step181200 : Forces 14 118 17 [1,3,10,0,9,12,5,15,7,11,16,6,2] [] Required := by
  refine collision 7 9 10 12 22 ?_
  decide +kernel

theorem step174452 : Forces 14 118 16 [1,3,10,0,9,12,5,15,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step181198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181199⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174453 : Forces 14 118 16 [1,3,10,0,9,12,5,0,7,11,15,6,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step162565 : Forces 14 118 15 [1,3,10,0,9,12,5,0,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step174450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174451⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174452⟩, True.intro⟩, True.intro⟩, step174453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136072 : Forces 14 118 14 [1,3,10,0,9,12,5,0,7,11,0,6,2] [] Required := by
  refine advance 0 3 ?_ step162565
  decide +kernel

theorem step92775 : Forces 14 118 13 [1,3,10,0,9,12,5,0,7,11,0,6,2] [] Required := by
  refine advance 1 3 ?_ step136072
  decide +kernel

theorem step92776 : Forces 14 118 13 [1,3,10,0,9,0,5,12,7,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad24c831468a41852082902),(1,p 0x16b5873182108)] ?_
  decide +kernel

theorem step92777 : Forces 14 118 13 [1,3,10,0,9,0,5,0,7,11,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step53365 : Forces 14 118 12 [1,3,10,0,9,0,5,0,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step92773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92774⟩, True.intro⟩, step92775⟩, True.intro⟩, step92776⟩, True.intro⟩, True.intro⟩, step92777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92778 : Forces 14 118 13 [1,3,10,0,9,0,5,0,7,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step92779 : Forces 14 118 13 [1,3,10,12,9,0,5,0,7,0,11,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b2d492a4a0e4473143188),(1,p 0xb94a49325071e398a)] ?_
  decide +kernel

theorem step92780 : Forces 14 118 13 [1,3,10,0,9,12,5,0,7,0,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step92781 : Forces 14 118 13 [1,3,10,0,9,0,5,12,7,0,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step92782 : Forces 14 118 13 [1,3,10,0,9,0,5,0,7,12,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step53366 : Forces 14 118 12 [1,3,10,0,9,0,5,0,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step92778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92779⟩, True.intro⟩, step92780⟩, True.intro⟩, step92781⟩, True.intro⟩, step92782⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28908 : Forces 14 118 11 [1,3,10,0,9,0,5,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step53361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step53362⟩, True.intro⟩, step53363⟩, True.intro⟩, step53364⟩, True.intro⟩, step53365⟩, step53366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53367 : Forces 14 118 12 [1,3,0,10,9,0,5,0,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step53368 : Forces 14 118 12 [1,3,11,10,9,0,5,0,7,0,0,6,2] [] Required := by
  refine priced 10001 [(714,p 0x6db35492a520e4c83143988),(715,p 0x36c94a493250722398a)] ?_
  decide +kernel

theorem step92783 : Forces 14 118 13 [1,3,0,10,9,11,5,0,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step92784 : Forces 14 118 13 [1,3,12,10,9,11,5,0,7,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step92785 : Forces 14 118 13 [1,3,0,10,9,11,5,12,7,0,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step92786 : Forces 14 118 13 [1,3,0,10,9,11,5,0,7,12,0,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step92787 : Forces 14 118 13 [1,3,0,10,9,11,5,0,7,0,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step53369 : Forces 14 118 12 [1,3,0,10,9,11,5,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step92783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92784⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92785⟩, True.intro⟩, step92786⟩, step92787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92788 : Forces 14 118 13 [1,3,0,10,9,0,5,11,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step92789 : Forces 14 118 13 [1,3,12,10,9,0,5,11,7,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step92790 : Forces 14 118 13 [1,3,0,10,9,12,5,11,7,0,0,6,2] [] Required := by
  refine priced 15 [(1,p 0x6db35491aa40b51c528c3c718838c2)] ?_
  decide +kernel

theorem step92791 : Forces 14 118 13 [1,3,0,10,9,0,5,11,7,12,0,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step92792 : Forces 14 118 13 [1,3,0,10,9,0,5,11,7,0,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step53370 : Forces 14 118 12 [1,3,0,10,9,0,5,11,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step92788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92789⟩, True.intro⟩, True.intro⟩, step92790⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92791⟩, step92792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53371 : Forces 14 118 12 [1,3,0,10,9,0,5,0,7,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step53372 : Forces 14 118 12 [1,3,0,10,9,0,5,0,7,0,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step28909 : Forces 14 118 11 [1,3,0,10,9,0,5,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step53367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53368⟩, True.intro⟩, True.intro⟩, step53369⟩, True.intro⟩, step53370⟩, True.intro⟩, step53371⟩, step53372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53373 : Forces 14 118 12 [1,3,0,0,9,10,5,0,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step53374 : Forces 14 118 12 [1,3,11,0,9,10,5,0,7,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step92793 : Forces 14 118 13 [1,3,0,11,9,10,5,0,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step92794 : Forces 14 118 13 [1,3,12,11,9,10,5,0,7,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step92795 : Forces 14 118 13 [1,3,0,11,9,10,5,12,7,0,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step92796 : Forces 14 118 13 [1,3,0,11,9,10,5,0,7,12,0,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step92797 : Forces 14 118 13 [1,3,0,11,9,10,5,0,7,0,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step53375 : Forces 14 118 12 [1,3,0,11,9,10,5,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step92793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92794⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92795⟩, True.intro⟩, step92796⟩, step92797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53376 : Forces 14 118 12 [1,3,0,0,9,10,5,11,7,0,0,6,2] [] Required := by
  refine priced 10006 [(417,p 0x36d9aa48d520628e294614a2933c718838c2),(1250,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step92798 : Forces 14 118 13 [1,3,0,0,9,10,5,0,7,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step92799 : Forces 14 118 13 [1,3,12,0,9,10,5,0,7,11,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step92800 : Forces 14 118 13 [1,3,0,12,9,10,5,0,7,11,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step92801 : Forces 14 118 13 [1,3,0,0,9,10,5,12,7,11,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step92802 : Forces 14 118 13 [1,3,0,0,9,10,5,0,7,11,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step53377 : Forces 14 118 12 [1,3,0,0,9,10,5,0,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step92798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92799⟩, step92800⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92801⟩, True.intro⟩, True.intro⟩, step92802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53378 : Forces 14 118 12 [1,3,0,0,9,10,5,0,7,0,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step28910 : Forces 14 118 11 [1,3,0,0,9,10,5,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step53373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53374⟩, step53375⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53376⟩, True.intro⟩, step53377⟩, step53378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53379 : Forces 14 118 12 [1,3,0,0,9,0,5,10,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step53380 : Forces 14 118 12 [1,3,11,0,9,0,5,10,7,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step92803 : Forces 14 118 13 [1,3,0,11,9,0,5,10,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step92804 : Forces 14 118 13 [1,3,12,11,9,0,5,10,7,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step92805 : Forces 14 118 13 [1,3,0,11,9,12,5,10,7,0,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step92806 : Forces 14 118 13 [1,3,0,11,9,0,5,10,7,12,0,6,2] [] Required := by
  refine priced 10000 [(278,p 0x1b356a1ab48c5a05ace4c831439882c518828c2),(833,p 0x6cd5a862d24c831439882c518828c2)] ?_
  decide +kernel

theorem step92807 : Forces 14 118 13 [1,3,0,11,9,0,5,10,7,0,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step53381 : Forces 14 118 12 [1,3,0,11,9,0,5,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step92803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92804⟩, True.intro⟩, True.intro⟩, step92805⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92806⟩, step92807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53382 : Forces 14 118 12 [1,3,0,0,9,11,5,10,7,0,0,6,2] [] Required := by
  refine priced 10006 [(417,p 0x36d9aa48d520628e294614a2933c718838c2),(1250,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step53383 : Forces 14 118 12 [1,3,0,0,9,0,5,10,7,11,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x1b356a1ab48b5a0a92628f2c518828c2),(1,p 0x1b356a1ab48b5a0990628f2c518828c2)] ?_
  decide +kernel

theorem step53384 : Forces 14 118 12 [1,3,0,0,9,0,5,10,7,0,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step28911 : Forces 14 118 11 [1,3,0,0,9,0,5,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step53379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53380⟩, step53381⟩, True.intro⟩, step53382⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53383⟩, step53384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53385 : Forces 14 118 12 [1,3,0,0,9,0,5,0,7,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step92808 : Forces 14 118 13 [1,3,11,0,9,0,5,0,7,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step92809 : Forces 14 118 13 [1,3,11,12,9,0,5,0,7,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25ca41c99062873103186)] ?_
  decide +kernel

theorem step92810 : Forces 14 118 13 [1,3,11,0,9,12,5,0,7,10,0,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step92811 : Forces 14 118 13 [1,3,11,0,9,0,5,12,7,10,0,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step92812 : Forces 14 118 13 [1,3,11,0,9,0,5,0,7,10,12,6,2] [] Required := by
  refine priced 10003 [(426,p 0x2a520e44731468a41852082902),(851,p 0x2a520e44731458a41842082102),(1063,p 0x42103c63142108)] ?_
  decide +kernel

theorem step53386 : Forces 14 118 12 [1,3,11,0,9,0,5,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step92808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92809⟩, True.intro⟩, step92810⟩, True.intro⟩, step92811⟩, True.intro⟩, True.intro⟩, step92812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53387 : Forces 14 118 12 [1,3,0,11,9,0,5,0,7,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step92813 : Forces 14 118 13 [1,3,0,0,9,11,5,0,7,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step92814 : Forces 14 118 13 [1,3,12,0,9,11,5,0,7,10,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step92815 : Forces 14 118 13 [1,3,0,12,9,11,5,0,7,10,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step92816 : Forces 14 118 13 [1,3,0,0,9,11,5,12,7,10,0,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step92817 : Forces 14 118 13 [1,3,0,0,9,11,5,0,7,10,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step53388 : Forces 14 118 12 [1,3,0,0,9,11,5,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step92813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92814⟩, step92815⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92816⟩, True.intro⟩, True.intro⟩, step92817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53389 : Forces 14 118 12 [1,3,0,0,9,0,5,11,7,10,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x1b356a1ab48b5a0a92628f2c518828c2),(1,p 0x1b356a1ab48b5a0990628f2c518828c2)] ?_
  decide +kernel

theorem step53390 : Forces 14 118 12 [1,3,0,0,9,0,5,0,7,10,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step28912 : Forces 14 118 11 [1,3,0,0,9,0,5,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step53385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53386⟩, step53387⟩, True.intro⟩, step53388⟩, True.intro⟩, step53389⟩, True.intro⟩, True.intro⟩, step53390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53391 : Forces 14 118 12 [1,3,0,0,9,0,5,0,7,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step92818 : Forces 14 118 13 [1,3,11,0,9,0,5,0,7,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step92819 : Forces 14 118 13 [1,3,11,12,9,0,5,0,7,0,10,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b2d492a4a0e4473143188),(1,p 0xb94a49325071e398a)] ?_
  decide +kernel

theorem step92820 : Forces 14 118 13 [1,3,11,0,9,12,5,0,7,0,10,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step92821 : Forces 14 118 13 [1,3,11,0,9,0,5,12,7,0,10,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step92822 : Forces 14 118 13 [1,3,11,0,9,0,5,0,7,12,10,6,2] [] Required := by
  refine priced 10003 [(426,p 0x2a520e44731468a41852082902),(851,p 0x2a520e44731458a41842082102),(1063,p 0x42103c63142108)] ?_
  decide +kernel

theorem step53392 : Forces 14 118 12 [1,3,11,0,9,0,5,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step92818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92819⟩, True.intro⟩, step92820⟩, True.intro⟩, step92821⟩, True.intro⟩, step92822⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92823 : Forces 14 118 13 [1,3,0,11,9,0,5,0,7,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step92824 : Forces 14 118 13 [1,3,12,11,9,0,5,0,7,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step136073 : Forces 14 118 14 [1,3,0,11,9,12,5,0,7,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step136074 : Forces 14 118 14 [1,3,13,11,9,12,5,0,7,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step136075 : Forces 14 118 14 [1,3,0,11,9,12,5,13,7,0,10,6,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step136076 : Forces 14 118 14 [1,3,0,11,9,12,5,0,7,13,10,6,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step92825 : Forces 14 118 13 [1,3,0,11,9,12,5,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step136073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136075⟩, True.intro⟩, step136076⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136077 : Forces 14 118 14 [1,3,0,11,9,0,5,12,7,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step136078 : Forces 14 118 14 [1,3,13,11,9,0,5,12,7,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step136079 : Forces 14 118 14 [1,3,0,11,9,13,5,12,7,0,10,6,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step136080 : Forces 14 118 14 [1,3,0,11,9,0,5,12,7,13,10,6,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step92826 : Forces 14 118 13 [1,3,0,11,9,0,5,12,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step136077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136078⟩, True.intro⟩, True.intro⟩, step136079⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136080⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92827 : Forces 14 118 13 [1,3,0,11,9,0,5,0,7,12,10,6,2] [] Required := by
  refine priced 9999 [(833,p 0x2e520e4c831439882c518828c2),(278,p 0x2a4a0e44731439882c518828c2)] ?_
  decide +kernel

theorem step53393 : Forces 14 118 12 [1,3,0,11,9,0,5,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step92823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92824⟩, True.intro⟩, True.intro⟩, step92825⟩, True.intro⟩, step92826⟩, True.intro⟩, step92827⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53394 : Forces 14 118 12 [1,3,0,0,9,11,5,0,7,0,10,6,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step53395 : Forces 14 118 12 [1,3,0,0,9,0,5,11,7,0,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step53396 : Forces 14 118 12 [1,3,0,0,9,0,5,0,7,11,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step28913 : Forces 14 118 11 [1,3,0,0,9,0,5,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step53391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53392⟩, step53393⟩, True.intro⟩, step53394⟩, True.intro⟩, step53395⟩, True.intro⟩, step53396⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15389 : Forces 14 118 10 [1,3,0,0,9,0,5,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step28907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28908⟩, step28909⟩, True.intro⟩, step28910⟩, True.intro⟩, step28911⟩, True.intro⟩, step28912⟩, step28913⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
