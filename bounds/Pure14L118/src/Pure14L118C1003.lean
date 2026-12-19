import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42282 : Forces 14 118 11 [3,1,0,9,0,6,0,8,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step42283 : Forces 14 118 11 [3,1,10,9,0,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 10000 [(1333,p 0xdb6a94941320e61e3148),(667,p 0xdaaa9294111ce61a3148),(667,p 0x5494a4294a)] ?_
  decide +kernel

theorem step42284 : Forces 14 118 11 [3,1,0,9,10,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x6db6cc4a0a92730939441c834618830c2),(555,p 0x36daa52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step42285 : Forces 14 118 11 [3,1,0,9,0,6,10,8,0,0,0,5,2] [] Required := by
  refine priced 10000 [(263,p 0x6db5ca4a04a4e25262239482c518820c2),(263,p 0x6db5ca4a04a4e252622394824418820c2),(263,p 0x6db54a4a04a4e252622394824418820c2),(790,p 0x6db54a4a04a4e25261e314824418820c2)] ?_
  decide +kernel

theorem step80805 : Forces 14 118 12 [3,1,0,9,0,6,0,8,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step80806 : Forces 14 118 12 [3,1,11,9,0,6,0,8,10,0,0,5,2] [] Required := by
  refine priced 40 [(1,p 0x36d9aa48b520a9473131ca40c51862883142),(2,p 0x6d7294914a41320e61a3148),(4,p 0x36b94a4911ce61a2948),(2,p 0x36a94a4911ce61a2948)] ?_
  decide +kernel

theorem step80807 : Forces 14 118 12 [3,1,0,9,11,6,0,8,10,0,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0x36d9aa48b520a92730939441c834618830c2),(454,p 0x36d9aa48b520a92730839439c834518828c2)] ?_
  decide +kernel

theorem step128885 : Forces 14 118 13 [3,1,0,9,0,6,11,8,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step128886 : Forces 14 118 13 [3,1,12,9,0,6,11,8,10,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step128887 : Forces 14 118 13 [3,1,0,9,12,6,11,8,10,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step128888 : Forces 14 118 13 [3,1,0,9,0,6,11,8,10,12,0,5,2] [] Required := by
  refine priced 10002 [(238,p 0x6cd5a86ad22d6826414834618830c2),(476,p 0x366ad42d691e394824418820c2),(715,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step128889 : Forces 14 118 13 [3,1,0,9,0,6,11,8,10,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step80808 : Forces 14 118 12 [3,1,0,9,0,6,11,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step128885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128886⟩, True.intro⟩, step128887⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128888⟩, step128889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80809 : Forces 14 118 12 [3,1,0,9,0,6,0,8,10,11,0,5,2] [] Required := by
  refine priced 10002 [(175,p 0x366ad435691ab41728e626414834618830c2),(176,p 0x366ad435691ab41528e622394834618830c2),(88,p 0x366ad4356916b41524e622394834618830c2),(789,p 0xd9ab51320e61e314824418820c2)] ?_
  decide +kernel

theorem step80810 : Forces 14 118 12 [3,1,0,9,0,6,0,8,10,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step42286 : Forces 14 118 11 [3,1,0,9,0,6,0,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step80805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80806⟩, True.intro⟩, step80807⟩, True.intro⟩, step80808⟩, True.intro⟩, True.intro⟩, step80809⟩, step80810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42287 : Forces 14 118 11 [3,1,0,9,0,6,0,8,0,10,0,5,2] [] Required := by
  refine priced 9996 [(370,p 0x6cd5a8d9a941528e626414834618830c2),(741,p 0x6cd5a8a94941320e61e314824418820c2),(185,p 0x6cd5a8a94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step80811 : Forces 14 118 12 [3,1,0,9,0,6,0,8,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step80812 : Forces 14 118 12 [3,1,11,9,0,6,0,8,0,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step80813 : Forces 14 118 12 [3,1,0,9,11,6,0,8,0,0,10,5,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step80814 : Forces 14 118 12 [3,1,0,9,0,6,11,8,0,0,10,5,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step128890 : Forces 14 118 13 [3,1,0,9,0,6,0,8,11,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step128891 : Forces 14 118 13 [3,1,12,9,0,6,0,8,11,0,10,5,2] [] Required := by
  refine priced 10002 [(667,p 0x1b294914a41320e61e3148),(1333,p 0xc94a4911ce61a3148),(667,p 0x5294447398314a)] ?_
  decide +kernel

theorem step128892 : Forces 14 118 13 [3,1,0,9,12,6,0,8,11,0,10,5,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step158622 : Forces 14 118 14 [3,1,0,9,0,6,12,8,11,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158623 : Forces 14 118 14 [3,1,13,9,0,6,12,8,11,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step158624 : Forces 14 118 14 [3,1,0,9,13,6,12,8,11,0,10,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step158625 : Forces 14 118 14 [3,1,0,9,0,6,12,8,11,13,10,5,2] [] Required := by
  refine priced 20 [(1,p 0x2239482c418820c2),(1,p 0x1e39482c418820c2),(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step128893 : Forces 14 118 13 [3,1,0,9,0,6,12,8,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step158622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158623⟩, True.intro⟩, step158624⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158625⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128894 : Forces 14 118 13 [3,1,0,9,0,6,0,8,11,12,10,5,2] [] Required := by
  refine priced 10000 [(175,p 0x1524e622414834518828c2),(351,p 0x1524e622394834518828c2),(176,p 0x1324e61e39482c518828c2),(351,p 0x1320e61e314824418820c2),(175,p 0x1320e61a314824418820c2),(176,p 0x39ce)] ?_
  decide +kernel

theorem step80815 : Forces 14 118 12 [3,1,0,9,0,6,0,8,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step128890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128891⟩, True.intro⟩, step128892⟩, True.intro⟩, step128893⟩, True.intro⟩, True.intro⟩, step128894⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80816 : Forces 14 118 12 [3,1,0,9,0,6,0,8,0,11,10,5,2] [] Required := by
  refine priced 10003 [(278,p 0xd9a941728e626414834618830c2),(278,p 0xb94941320e61e314824418820c2),(555,p 0xa94941320e61e314824418820c2),(278,p 0xa94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step42288 : Forces 14 118 11 [3,1,0,9,0,6,0,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step80811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80812⟩, True.intro⟩, step80813⟩, True.intro⟩, step80814⟩, True.intro⟩, step80815⟩, step80816⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22465 : Forces 14 118 10 [3,1,0,9,0,6,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step42282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42283⟩, True.intro⟩, step42284⟩, True.intro⟩, step42285⟩, True.intro⟩, step42286⟩, step42287⟩, step42288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42289 : Forces 14 118 11 [3,1,0,0,9,6,0,8,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step42290 : Forces 14 118 11 [3,1,10,0,9,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2ea92948739c2108)] ?_
  decide +kernel

theorem step42291 : Forces 14 118 11 [3,1,0,10,9,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x6db6cc4a0a92730939441c834618830c2),(555,p 0x36daa52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step42292 : Forces 14 118 11 [3,1,0,0,9,6,10,8,0,0,0,5,2] [] Required := by
  refine priced 9998 [(112,p 0x6db6cc4a0524e29261292913c718830c2),(113,p 0x6db6cc4a0524e292612929134618830c2),(112,p 0x6db6cb4a0524e292612929134618830c2),(337,p 0x36dae5250252712930f2c518820c2),(1011,p 0xdaea92940b1c318818c2)] ?_
  decide +kernel

theorem step42293 : Forces 14 118 11 [3,1,0,0,9,6,0,8,10,0,0,5,2] [] Required := by
  refine priced 10003 [(351,p 0x6db35491aa41528e612729134618830c2),(351,p 0x6db35491aa41524e612728f34618830c2),(526,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step80817 : Forces 14 118 12 [3,1,0,0,9,6,0,8,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step80818 : Forces 14 118 12 [3,1,11,0,9,6,0,8,0,10,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step80819 : Forces 14 118 12 [3,1,0,11,9,6,0,8,0,10,0,5,2] [] Required := by
  refine priced 10003 [(667,p 0x366ad46cd4a0a92730839441c834618830c2),(333,p 0x1b356a2a525044839839ca24418820c2)] ?_
  decide +kernel

theorem step128895 : Forces 14 118 13 [3,1,0,0,9,6,11,8,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step128896 : Forces 14 118 13 [3,1,12,0,9,6,11,8,0,10,0,5,2] [] Required := by
  refine priced 10002 [(323,p 0x1b356a365a50292714930949478c41862083102),(967,p 0x6cd5a8a94940949c68841842082102),(968,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step128897 : Forces 14 118 13 [3,1,0,12,9,6,11,8,0,10,0,5,2] [] Required := by
  refine priced 42 [(2,p 0xd9ab51b352814938a4984a4a3c618830c2),(2,p 0x1b356a2a525024418820c2),(1,p 0x1b356a2a525024318818c2)] ?_
  decide +kernel

theorem step128898 : Forces 14 118 13 [3,1,0,0,9,6,11,8,12,10,0,5,2] [] Required := by
  refine priced 10003 [(755,p 0x366ad435691ab40f34618830c2),(188,p 0xd96b5091c318818c2),(189,p 0x2d6b0e18c4)] ?_
  decide +kernel

theorem step128899 : Forces 14 118 13 [3,1,0,0,9,6,11,8,0,10,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step80820 : Forces 14 118 12 [3,1,0,0,9,6,11,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step128895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128896⟩, step128897⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128898⟩, True.intro⟩, step128899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80821 : Forces 14 118 12 [3,1,0,0,9,6,0,8,11,10,0,5,2] [] Required := by
  refine priced 80 [(2,p 0x366ad435691ab41528e612728f34618830c2),(3,p 0x366ad4356918b41528e612728f34618830c2),(1,p 0x366ad4356918b41524e612728f34618828c2),(3,p 0x6cb5a888e73091c318818c2)] ?_
  decide +kernel

theorem step128900 : Forces 14 118 13 [3,1,0,0,9,6,0,8,0,10,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step128901 : Forces 14 118 13 [3,1,12,0,9,6,0,8,0,10,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step128902 : Forces 14 118 13 [3,1,0,12,9,6,0,8,0,10,11,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step128903 : Forces 14 118 13 [3,1,0,0,9,6,12,8,0,10,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step128904 : Forces 14 118 13 [3,1,0,0,9,6,0,8,12,10,11,5,2] [] Required := by
  refine priced 10003 [(667,p 0x1528e612728f34618830c2),(666,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step80822 : Forces 14 118 12 [3,1,0,0,9,6,0,8,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step128900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128901⟩, step128902⟩, True.intro⟩, True.intro⟩, step128903⟩, True.intro⟩, step128904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42294 : Forces 14 118 11 [3,1,0,0,9,6,0,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step80817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80818⟩, step80819⟩, True.intro⟩, True.intro⟩, step80820⟩, True.intro⟩, step80821⟩, True.intro⟩, step80822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42295 : Forces 14 118 11 [3,1,0,0,9,6,0,8,0,0,10,5,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step22466 : Forces 14 118 10 [3,1,0,0,9,6,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step42289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42290⟩, step42291⟩, True.intro⟩, True.intro⟩, step42292⟩, True.intro⟩, step42293⟩, step42294⟩, step42295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22467 : Forces 14 118 10 [3,1,0,0,0,6,9,8,0,0,0,5,2] [] Required := by
  refine priced 6 [(1,p 0xdb6a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step42296 : Forces 14 118 11 [3,1,0,0,0,6,0,8,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step42297 : Forces 14 118 11 [3,1,10,0,0,6,0,8,9,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2e52941ce7162108)] ?_
  decide +kernel

theorem step80823 : Forces 14 118 12 [3,1,0,10,0,6,0,8,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step80824 : Forces 14 118 12 [3,1,11,10,0,6,0,8,9,0,0,5,2] [] Required := by
  refine priced 40 [(1,p 0x36d9aa48b520a9473131ca40c51862883142),(2,p 0x6d7294914a41320e61a3148),(4,p 0x36b94a4911ce61a2948),(2,p 0x36a94a4911ce61a2948)] ?_
  decide +kernel

theorem step80825 : Forces 14 118 12 [3,1,0,10,11,6,0,8,9,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step80826 : Forces 14 118 12 [3,1,0,10,0,6,11,8,9,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step80827 : Forces 14 118 12 [3,1,0,10,0,6,0,8,9,11,0,5,2] [] Required := by
  refine priced 10003 [(185,p 0x366ad435691ab41528e626414834618830c2),(371,p 0x366ad435691ab41528e622394834618830c2),(370,p 0x1b356a16b49324e61e314824418820c2),(185,p 0xd96b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step128905 : Forces 14 118 13 [3,1,0,10,0,6,0,8,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step128906 : Forces 14 118 13 [3,1,12,10,0,6,0,8,9,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step128907 : Forces 14 118 13 [3,1,0,10,12,6,0,8,9,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step128908 : Forces 14 118 13 [3,1,0,10,0,6,12,8,9,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step128909 : Forces 14 118 13 [3,1,0,10,0,6,0,8,9,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step80828 : Forces 14 118 12 [3,1,0,10,0,6,0,8,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step128905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128906⟩, True.intro⟩, step128907⟩, True.intro⟩, step128908⟩, True.intro⟩, True.intro⟩, step128909⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42298 : Forces 14 118 11 [3,1,0,10,0,6,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step80823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80824⟩, True.intro⟩, step80825⟩, True.intro⟩, step80826⟩, True.intro⟩, True.intro⟩, step80827⟩, step80828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42299 : Forces 14 118 11 [3,1,0,0,10,6,0,8,9,0,0,5,2] [] Required := by
  refine priced 10003 [(351,p 0x6db35491aa41528e612729134618830c2),(351,p 0x6db35491aa41524e612728f34618830c2),(526,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step42300 : Forces 14 118 11 [3,1,0,0,0,6,10,8,9,0,0,5,2] [] Required := by
  refine priced 10002 [(833,p 0x1b6cb524529044d24418820c2),(834,p 0x1b64a524529044d24418820c2)] ?_
  decide +kernel

theorem step42301 : Forces 14 118 11 [3,1,0,0,0,6,0,8,9,10,0,5,2] [] Required := by
  refine priced 10001 [(526,p 0x6cd5a86ad235682a51cc4cf34618830c2),(527,p 0x366ad42d692649cc3cd24418820c2)] ?_
  decide +kernel

theorem step42302 : Forces 14 118 11 [3,1,0,0,0,6,0,8,9,0,10,5,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step22468 : Forces 14 118 10 [3,1,0,0,0,6,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step42296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42297⟩, step42298⟩, step42299⟩, True.intro⟩, step42300⟩, True.intro⟩, True.intro⟩, step42301⟩, step42302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42303 : Forces 14 118 11 [3,1,0,0,0,6,0,8,0,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step128910 : Forces 14 118 13 [3,1,10,0,0,6,0,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step128911 : Forces 14 118 13 [3,1,10,12,0,6,0,8,0,9,0,5,2] [] Required := by
  refine priced 5 [(1,p 0x6cc5a8a94941120e61a3148),(1,p 0x12948739c294a)] ?_
  decide +kernel

theorem step158626 : Forces 14 118 14 [3,1,10,0,12,6,0,8,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step158627 : Forces 14 118 14 [3,1,10,13,12,6,0,8,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step158628 : Forces 14 118 14 [3,1,10,0,12,6,13,8,0,9,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x6cd5a8a94940949c68841842082102),(1666,p 0x4a52)] ?_
  decide +kernel

theorem step180295 : Forces 14 118 16 [3,1,10,0,12,6,0,8,13,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step180296 : Forces 14 118 16 [3,1,10,15,12,6,0,8,13,9,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x1b356a1ab48c5a0a94730839439c8)] ?_
  decide +kernel

theorem step180297 : Forces 14 118 16 [3,1,10,0,12,6,15,8,13,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step180298 : Forces 14 118 16 [3,1,10,0,12,6,0,8,13,9,15,5,2] [] Required := by
  refine collision 8 10 10 13 22 ?_
  decide +kernel

theorem step172654 : Forces 14 118 15 [3,1,10,0,12,6,0,8,13,9,0,5,2] [] Required := by
  refine splitGap ?_ step180295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180296⟩, True.intro⟩, True.intro⟩, step180297⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158629 : Forces 14 118 14 [3,1,10,0,12,6,0,8,13,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step172654
  decide +kernel

theorem step158630 : Forces 14 118 14 [3,1,10,0,12,6,0,8,0,9,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step128912 : Forces 14 118 13 [3,1,10,0,12,6,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step158626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158627⟩, True.intro⟩, True.intro⟩, step158628⟩, True.intro⟩, step158629⟩, True.intro⟩, step158630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128913 : Forces 14 118 13 [3,1,10,0,0,6,12,8,0,9,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2a525025271e68841842082102),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step158631 : Forces 14 118 14 [3,1,10,0,0,6,0,8,12,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step158632 : Forces 14 118 14 [3,1,10,13,0,6,0,8,12,9,0,5,2] [] Required := by
  refine priced 4 [(1,p 0xd96b51120e61a2948)] ?_
  decide +kernel

theorem step180299 : Forces 14 118 16 [3,1,10,0,13,6,0,8,12,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step180300 : Forces 14 118 16 [3,1,10,15,13,6,0,8,12,9,0,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step180301 : Forces 14 118 16 [3,1,10,0,13,6,15,8,12,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step180302 : Forces 14 118 16 [3,1,10,0,13,6,0,8,12,9,15,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step172655 : Forces 14 118 15 [3,1,10,0,13,6,0,8,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step180299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180300⟩, True.intro⟩, True.intro⟩, step180301⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158633 : Forces 14 118 14 [3,1,10,0,13,6,0,8,12,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step172655
  decide +kernel

theorem step158634 : Forces 14 118 14 [3,1,10,0,0,6,13,8,12,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step158635 : Forces 14 118 14 [3,1,10,0,0,6,0,8,12,9,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step128914 : Forces 14 118 13 [3,1,10,0,0,6,0,8,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step158631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158632⟩, step158633⟩, True.intro⟩, step158634⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128915 : Forces 14 118 13 [3,1,10,0,0,6,0,8,0,9,12,5,2] [] Required := by
  refine priced 11 [(2,p 0xa94941120e61a58841842082102),(1,p 0x99294111ce61a2108),(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step80829 : Forces 14 118 12 [3,1,10,0,0,6,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step128910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step128911⟩, step128912⟩, True.intro⟩, step128913⟩, True.intro⟩, step128914⟩, True.intro⟩, step128915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42304 : Forces 14 118 11 [3,1,10,0,0,6,0,8,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step80829
  decide +kernel

theorem step42305 : Forces 14 118 11 [3,1,0,10,0,6,0,8,0,9,0,5,2] [] Required := by
  refine priced 9996 [(180,p 0x6cd5a8d9a941728e626414834618830c2),(90,p 0x6cd5a8d9a941524e622414834618830c2),(45,p 0x6cd5a8d9a941524e622394834618830c2),(90,p 0x6cd5a8d96941524e622394834618830c2),(856,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step80830 : Forces 14 118 12 [3,1,0,0,10,6,0,8,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step158636 : Forces 14 118 14 [3,1,11,0,10,6,0,8,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step158637 : Forces 14 118 14 [3,1,11,13,10,6,0,8,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step172656 : Forces 14 118 15 [3,1,11,0,10,6,13,8,0,9,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step172657 : Forces 14 118 15 [3,1,11,14,10,6,13,8,0,9,0,5,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step186343 : Forces 14 118 18 [3,1,11,0,10,6,13,8,14,9,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186344 : Forces 14 118 18 [3,1,11,17,10,6,13,8,14,9,0,5,2] [] Required := by
  refine collision 2 6 6 10 44 ?_
  decide +kernel

theorem step186345 : Forces 14 118 18 [3,1,11,0,10,6,13,8,14,9,17,5,2] [] Required := by
  refine collision 7 9 10 12 22 ?_
  decide +kernel

theorem step184647 : Forces 14 118 17 [3,1,11,0,10,6,13,8,14,9,0,5,2] [] Required := by
  refine splitGap ?_ step186343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180303 : Forces 14 118 16 [3,1,11,0,10,6,13,8,14,9,0,5,2] [] Required := by
  refine advance 4 6 ?_ step184647
  decide +kernel

theorem step172658 : Forces 14 118 15 [3,1,11,0,10,6,13,8,14,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step180303
  decide +kernel

theorem step172659 : Forces 14 118 15 [3,1,11,0,10,6,13,8,0,9,14,5,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step158638 : Forces 14 118 14 [3,1,11,0,10,6,13,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step172656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172657⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172658⟩, True.intro⟩, step172659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172660 : Forces 14 118 15 [3,1,11,0,10,6,0,8,13,9,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step172661 : Forces 14 118 15 [3,1,11,14,10,6,0,8,13,9,0,5,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step172662 : Forces 14 118 15 [3,1,11,0,10,6,14,8,13,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step172663 : Forces 14 118 15 [3,1,11,0,10,6,0,8,13,9,14,5,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step158639 : Forces 14 118 14 [3,1,11,0,10,6,0,8,13,9,0,5,2] [] Required := by
  refine splitGap ?_ step172660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172661⟩, True.intro⟩, True.intro⟩, step172662⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158640 : Forces 14 118 14 [3,1,11,0,10,6,0,8,0,9,13,5,2] [] Required := by
  refine priced 5000 [(769,p 0x54a4a0890730739468841842082102),(385,p 0x2a4a504473982108),(769,p 0x4a52)] ?_
  decide +kernel

theorem step128916 : Forces 14 118 13 [3,1,11,0,10,6,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step158636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158637⟩, True.intro⟩, True.intro⟩, step158638⟩, True.intro⟩, step158639⟩, True.intro⟩, step158640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80831 : Forces 14 118 12 [3,1,11,0,10,6,0,8,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step128916
  decide +kernel

theorem step80832 : Forces 14 118 12 [3,1,0,11,10,6,0,8,0,9,0,5,2] [] Required := by
  refine priced 10002 [(208,p 0x366ad46cd4a0a94730939441c834618830c2),(209,p 0x366ad46cd4a0a92730839441c834618830c2),(833,p 0x1b356a2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step128917 : Forces 14 118 13 [3,1,0,0,10,6,11,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step128918 : Forces 14 118 13 [3,1,12,0,10,6,11,8,0,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step128919 : Forces 14 118 13 [3,1,0,12,10,6,11,8,0,9,0,5,2] [] Required := by
  refine priced 42 [(2,p 0xd9ab51b352814938a4984a4a3c618830c2),(2,p 0x1b356a2a525024418820c2),(1,p 0x1b356a2a525024318818c2)] ?_
  decide +kernel

theorem step128920 : Forces 14 118 13 [3,1,0,0,10,6,11,8,12,9,0,5,2] [] Required := by
  refine priced 10003 [(755,p 0x366ad435691ab40f34618830c2),(188,p 0xd96b5091c318818c2),(189,p 0x2d6b0e18c4)] ?_
  decide +kernel

theorem step128921 : Forces 14 118 13 [3,1,0,0,10,6,11,8,0,9,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step80833 : Forces 14 118 12 [3,1,0,0,10,6,11,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step128917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128918⟩, step128919⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128920⟩, True.intro⟩, step128921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80834 : Forces 14 118 12 [3,1,0,0,10,6,0,8,11,9,0,5,2] [] Required := by
  refine priced 80 [(2,p 0x366ad435691ab41528e612728f34618830c2),(3,p 0x366ad4356918b41528e612728f34618830c2),(1,p 0x366ad4356918b41524e612728f34618828c2),(3,p 0x6cb5a888e73091c318818c2)] ?_
  decide +kernel

theorem step80835 : Forces 14 118 12 [3,1,0,0,10,6,0,8,0,9,11,5,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step42306 : Forces 14 118 11 [3,1,0,0,10,6,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step80830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80831⟩, step80832⟩, True.intro⟩, True.intro⟩, step80833⟩, True.intro⟩, step80834⟩, True.intro⟩, step80835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42307 : Forces 14 118 11 [3,1,0,0,0,6,10,8,0,9,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step42308 : Forces 14 118 11 [3,1,0,0,0,6,0,8,10,9,0,5,2] [] Required := by
  refine priced 10004 [(556,p 0x6cd5a86ad235682a51cc4cf34618830c2),(555,p 0x1b356a2641cc3cb24418820c2)] ?_
  decide +kernel

theorem step42309 : Forces 14 118 11 [3,1,0,0,0,6,0,8,0,9,10,5,2] [] Required := by
  refine priced 10000 [(909,p 0x1729282641cc3cd24418820c2),(455,p 0x1729282641cc3cd24418818c2),(454,p 0x1529282241cc34d24418818c2)] ?_
  decide +kernel

theorem step22469 : Forces 14 118 10 [3,1,0,0,0,6,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step42303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42304⟩, step42305⟩, step42306⟩, True.intro⟩, step42307⟩, True.intro⟩, step42308⟩, True.intro⟩, step42309⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
