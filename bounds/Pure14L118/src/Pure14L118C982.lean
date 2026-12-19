import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22278 : Forces 14 118 10 [3,1,0,7,0,0,0,0,5,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa9a2394834518828c2),(2,p 0x1b6ca524aa689e314824418820c2),(2,p 0x1b294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step22279 : Forces 14 118 10 [3,1,9,7,0,0,0,0,5,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925d54d11ca40c51852882942),(2,p 0x1b6ca524aa689e3148),(2,p 0x1b294a2689e314a)] ?_
  decide +kernel

theorem step22280 : Forces 14 118 10 [3,1,0,7,9,0,0,0,5,0,0,6,2] [] Required := by
  refine priced 10000 [(462,p 0xdb66a925d54c9314398834518828c2),(307,p 0xdb66a925d54c8314398834518828c2),(154,p 0xdb66a925534c7314398834518828c2),(77,p 0x6d529492699e318a2c418820c2),(231,p 0x1ab5933c631818c6)] ?_
  decide +kernel

theorem step41729 : Forces 14 118 11 [3,1,0,7,0,9,0,0,5,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step41730 : Forces 14 118 11 [3,1,10,7,0,9,0,0,5,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492ea9273111ca40c51852882942),(2,p 0xdb6529255320e61e3148),(2,p 0xd94a513447398314a)] ?_
  decide +kernel

theorem step41731 : Forces 14 118 11 [3,1,0,7,10,9,0,0,5,0,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x6db35492ea92730939441c834618830c2),(454,p 0x6db35492ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step79862 : Forces 14 118 12 [3,1,0,7,0,9,10,0,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step79863 : Forces 14 118 12 [3,1,11,7,0,9,10,0,5,0,0,6,2] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step79864 : Forces 14 118 12 [3,1,0,7,11,9,10,0,5,0,0,6,2] [] Required := by
  refine priced 42 [(1,p 0x1b6cd524b948389418420a34618830c2),(2,p 0x1b6cd524b948389418420a34518828c2),(1,p 0x1b6cd524a928389418420a34518828c2)] ?_
  decide +kernel

theorem step127948 : Forces 14 118 13 [3,1,0,7,0,9,10,11,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step127949 : Forces 14 118 13 [3,1,12,7,0,9,10,11,5,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step127950 : Forces 14 118 13 [3,1,0,7,12,9,10,11,5,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step127951 : Forces 14 118 13 [3,1,0,7,0,9,10,11,5,12,0,6,2] [] Required := by
  refine priced 28 [(2,p 0x6cd5a86ad22d6822394834518828c2),(1,p 0x366ad431691e31482c418820c2)] ?_
  decide +kernel

theorem step158270 : Forces 14 118 14 [3,1,0,7,0,9,10,11,5,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158271 : Forces 14 118 14 [3,1,13,7,0,9,10,11,5,0,12,6,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step158272 : Forces 14 118 14 [3,1,0,7,13,9,10,11,5,0,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step158273 : Forces 14 118 14 [3,1,0,7,0,9,10,11,5,13,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step127952 : Forces 14 118 13 [3,1,0,7,0,9,10,11,5,0,12,6,2] [] Required := by
  refine splitGap ?_ step158270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158271⟩, True.intro⟩, step158272⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158273⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79865 : Forces 14 118 12 [3,1,0,7,0,9,10,11,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step127948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127949⟩, True.intro⟩, step127950⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127951⟩, step127952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79866 : Forces 14 118 12 [3,1,0,7,0,9,10,0,5,11,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x366ad435692e520e250622394834518828c2),(1,p 0x1b356a2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step79867 : Forces 14 118 12 [3,1,0,7,0,9,10,0,5,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step41732 : Forces 14 118 11 [3,1,0,7,0,9,10,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step79862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79863⟩, True.intro⟩, step79864⟩, True.intro⟩, True.intro⟩, step79865⟩, True.intro⟩, step79866⟩, step79867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79868 : Forces 14 118 12 [3,1,0,7,0,9,0,10,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step79869 : Forces 14 118 12 [3,1,11,7,0,9,0,10,5,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step79870 : Forces 14 118 12 [3,1,0,7,11,9,0,10,5,0,0,6,2] [] Required := by
  refine priced 42 [(1,p 0x36d9aa48b520a92730839439c834618830c2),(2,p 0x36d9aa48b520a92730839439c834518828c2),(1,p 0x36d9aa48a520992730839439c834518828c2)] ?_
  decide +kernel

theorem step127953 : Forces 14 118 13 [3,1,0,7,0,9,11,10,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step127954 : Forces 14 118 13 [3,1,12,7,0,9,11,10,5,0,0,6,2] [] Required := by
  refine collision 1 4 5 7 20 ?_
  decide +kernel

theorem step127955 : Forces 14 118 13 [3,1,0,7,12,9,11,10,5,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step127956 : Forces 14 118 13 [3,1,0,7,0,9,11,10,5,12,0,6,2] [] Required := by
  refine priced 28 [(2,p 0x6cd5a86ad22d6822394834518828c2),(1,p 0x366ad431691e31482c418820c2)] ?_
  decide +kernel

theorem step127957 : Forces 14 118 13 [3,1,0,7,0,9,11,10,5,0,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step79871 : Forces 14 118 12 [3,1,0,7,0,9,11,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step127953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127954⟩, True.intro⟩, step127955⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127956⟩, step127957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79872 : Forces 14 118 12 [3,1,0,7,0,9,0,10,5,11,0,6,2] [] Required := by
  refine priced 102 [(7,p 0x366ad435691ab41528e622394834618830c2),(2,p 0x1b356a16b49320e61a314824418820c2),(1,p 0xd96b51120e61a294824418820c2)] ?_
  decide +kernel

theorem step127958 : Forces 14 118 13 [3,1,0,7,0,9,0,10,5,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step127959 : Forces 14 118 13 [3,1,12,7,0,9,0,10,5,0,11,6,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step127960 : Forces 14 118 13 [3,1,0,7,12,9,0,10,5,0,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step158274 : Forces 14 118 14 [3,1,0,7,0,9,12,10,5,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158275 : Forces 14 118 14 [3,1,13,7,0,9,12,10,5,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step158276 : Forces 14 118 14 [3,1,0,7,13,9,12,10,5,0,11,6,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step158277 : Forces 14 118 14 [3,1,0,7,0,9,12,10,5,13,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step127961 : Forces 14 118 13 [3,1,0,7,0,9,12,10,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step158274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158275⟩, True.intro⟩, step158276⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158277⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127962 : Forces 14 118 13 [3,1,0,7,0,9,0,10,5,12,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step79873 : Forces 14 118 12 [3,1,0,7,0,9,0,10,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step127958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127959⟩, True.intro⟩, step127960⟩, True.intro⟩, step127961⟩, True.intro⟩, True.intro⟩, step127962⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41733 : Forces 14 118 11 [3,1,0,7,0,9,0,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step79868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79869⟩, True.intro⟩, step79870⟩, True.intro⟩, step79871⟩, True.intro⟩, True.intro⟩, step79872⟩, step79873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41734 : Forces 14 118 11 [3,1,0,7,0,9,0,0,5,10,0,6,2] [] Required := by
  refine priced 10003 [(556,p 0x6cd5a86ad25d528e622394834618830c2),(555,p 0x6cd5a862d255324e61e314824418820c2)] ?_
  decide +kernel

theorem step79874 : Forces 14 118 12 [3,1,0,7,0,9,0,0,5,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step79875 : Forces 14 118 12 [3,1,11,7,0,9,0,0,5,0,10,6,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step79876 : Forces 14 118 12 [3,1,0,7,11,9,0,0,5,0,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step79877 : Forces 14 118 12 [3,1,0,7,0,9,11,0,5,0,10,6,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e25061e39482c518828c2)] ?_
  decide +kernel

theorem step79878 : Forces 14 118 12 [3,1,0,7,0,9,0,11,5,0,10,6,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step79879 : Forces 14 118 12 [3,1,0,7,0,9,0,0,5,11,10,6,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step41735 : Forces 14 118 11 [3,1,0,7,0,9,0,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step79874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79875⟩, True.intro⟩, step79876⟩, True.intro⟩, step79877⟩, step79878⟩, True.intro⟩, step79879⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22281 : Forces 14 118 10 [3,1,0,7,0,9,0,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step41729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41730⟩, True.intro⟩, step41731⟩, True.intro⟩, step41732⟩, step41733⟩, True.intro⟩, step41734⟩, step41735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41736 : Forces 14 118 11 [3,1,0,7,0,0,9,0,5,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step41737 : Forces 14 118 11 [3,1,10,7,0,0,9,0,5,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4d11ca40c51852882942),(2,p 0xdb6529254941c89e3148),(2,p 0xd94a51321071e314a)] ?_
  decide +kernel

theorem step41738 : Forces 14 118 11 [3,1,0,7,10,0,9,0,5,0,0,6,2] [] Required := by
  refine priced 4999 [(345,p 0x6db35492e520e4c8314398834518828c2),(172,p 0x6db2d492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step79880 : Forces 14 118 12 [3,1,0,7,0,10,9,0,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step79881 : Forces 14 118 12 [3,1,11,7,0,10,9,0,5,0,0,6,2] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step79882 : Forces 14 118 12 [3,1,0,7,11,10,9,0,5,0,0,6,2] [] Required := by
  refine priced 42 [(1,p 0x1b6cd524b948389418420a34618830c2),(2,p 0x1b6cd524b948389418420a34518828c2),(1,p 0x1b6cd524a928389418420a34518828c2)] ?_
  decide +kernel

theorem step79883 : Forces 14 118 12 [3,1,0,7,0,10,9,11,5,0,0,6,2] [] Required := by
  refine priced 33 [(1,p 0x1b6cd5245a9029472239482c518828c2),(2,p 0x1b6cd524529029472239482c518828c2),(1,p 0x6d529491a294824418820c2)] ?_
  decide +kernel

theorem step79884 : Forces 14 118 12 [3,1,0,7,0,10,9,0,5,11,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x366ad435692e520e250622394834518828c2),(1,p 0x1b356a2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step79885 : Forces 14 118 12 [3,1,0,7,0,10,9,0,5,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step41739 : Forces 14 118 11 [3,1,0,7,0,10,9,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step79880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79881⟩, True.intro⟩, step79882⟩, True.intro⟩, True.intro⟩, step79883⟩, True.intro⟩, step79884⟩, step79885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41740 : Forces 14 118 11 [3,1,0,7,0,0,9,10,5,0,0,6,2] [] Required := by
  refine priced 9999 [(78,p 0x6db35491aa40b51caa6494834618830c2),(78,p 0x6db35491aa40b51caa6414834618828c2),(547,p 0x6db354916a40a51c9a239482c518828c2),(547,p 0x1b5ca52489a314824418820c2)] ?_
  decide +kernel

theorem step41741 : Forces 14 118 11 [3,1,0,7,0,0,9,0,5,10,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a86ad25ca41c9a2394834518828c2),(1,p 0x366ad454941c89e314824418820c2)] ?_
  decide +kernel

theorem step41742 : Forces 14 118 11 [3,1,0,7,0,0,9,0,5,0,10,6,2] [] Required := by
  refine priced 9997 [(392,p 0x366a925ca41c9a239482c518828c2),(588,p 0x366a9254941c99e39482c518828c2),(196,p 0x2a52924c941c79a294824418820c2),(197,p 0x21081a294a),(980,p 0x8420318c)] ?_
  decide +kernel

theorem step22282 : Forces 14 118 10 [3,1,0,7,0,0,9,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step41736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41737⟩, True.intro⟩, step41738⟩, step41739⟩, True.intro⟩, step41740⟩, True.intro⟩, step41741⟩, step41742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41743 : Forces 14 118 11 [3,1,0,7,0,0,0,9,5,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step41744 : Forces 14 118 11 [3,1,10,7,0,0,0,9,5,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step41745 : Forces 14 118 11 [3,1,0,7,10,0,0,9,5,0,0,6,2] [] Required := by
  refine priced 68 [(1,p 0x6db354916a4154c9314418834618830c2),(5,p 0x6db354916a4154c8314398834518828c2),(1,p 0x36a94a4933c6314318824418820c2)] ?_
  decide +kernel

theorem step79886 : Forces 14 118 12 [3,1,0,7,0,10,0,9,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step79887 : Forces 14 118 12 [3,1,11,7,0,10,0,9,5,0,0,6,2] [] Required := by
  refine priced 40 [(1,p 0x36d9aa48b520a9473131ca40c51862883142),(2,p 0x6d7294914a41320e61a3148),(4,p 0x36b94a4911ce61a2948),(2,p 0x36a94a4911ce61a2948)] ?_
  decide +kernel

theorem step79888 : Forces 14 118 12 [3,1,0,7,11,10,0,9,5,0,0,6,2] [] Required := by
  refine priced 10006 [(313,p 0x36d9aa48b520a92730839439c834618830c2),(312,p 0x36d9aa48b520a92730839439c834518828c2),(313,p 0x36d9aa48b520992730839439c834518828c2)] ?_
  decide +kernel

theorem step79889 : Forces 14 118 12 [3,1,0,7,0,10,11,9,5,0,0,6,2] [] Required := by
  refine priced 10005 [(556,p 0x36d9aa48d5205a8e294626414834618830c2),(277,p 0xdae529229481a294824418820c2),(278,p 0x6d529491a294824418820c2)] ?_
  decide +kernel

theorem step79890 : Forces 14 118 12 [3,1,0,7,0,10,0,9,5,11,0,6,2] [] Required := by
  refine priced 102 [(7,p 0x366ad435691ab41528e622394834618830c2),(2,p 0x1b356a16b49320e61a314824418820c2),(1,p 0xd96b51120e61a294824418820c2)] ?_
  decide +kernel

theorem step127963 : Forces 14 118 13 [3,1,0,7,0,10,0,9,5,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step127964 : Forces 14 118 13 [3,1,12,7,0,10,0,9,5,0,11,6,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step127965 : Forces 14 118 13 [3,1,0,7,12,10,0,9,5,0,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step158278 : Forces 14 118 14 [3,1,0,7,0,10,12,9,5,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158279 : Forces 14 118 14 [3,1,13,7,0,10,12,9,5,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step158280 : Forces 14 118 14 [3,1,0,7,13,10,12,9,5,0,11,6,2] [] Required := by
  refine priced 10000 [(455,p 0xd9aa48b520528e34618830c2),(454,p 0xd9aa48b520528e34518828c2)] ?_
  decide +kernel

theorem step158281 : Forces 14 118 14 [3,1,0,7,0,10,12,9,5,13,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step127966 : Forces 14 118 13 [3,1,0,7,0,10,12,9,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step158278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158279⟩, True.intro⟩, step158280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158281⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127967 : Forces 14 118 13 [3,1,0,7,0,10,0,9,5,12,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step79891 : Forces 14 118 12 [3,1,0,7,0,10,0,9,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step127963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127964⟩, True.intro⟩, step127965⟩, True.intro⟩, step127966⟩, True.intro⟩, True.intro⟩, step127967⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41746 : Forces 14 118 11 [3,1,0,7,0,10,0,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step79886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79887⟩, True.intro⟩, step79888⟩, True.intro⟩, step79889⟩, True.intro⟩, True.intro⟩, step79890⟩, step79891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41747 : Forces 14 118 11 [3,1,0,7,0,0,10,9,5,0,0,6,2] [] Required := by
  refine priced 9999 [(78,p 0x6db35491aa40b51caa6494834618830c2),(78,p 0x6db35491aa40b51caa6414834618828c2),(547,p 0x6db354916a40a51c9a239482c518828c2),(547,p 0x1b5ca52489a314824418820c2)] ?_
  decide +kernel

theorem step41748 : Forces 14 118 11 [3,1,0,7,0,0,0,9,5,10,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x6cd5a86ad235682aaa2394834518828c2),(454,p 0x6cd5a86ad22d682a9a2394834518828c2),(455,p 0x3c631818c6)] ?_
  decide +kernel

theorem step41749 : Forces 14 118 11 [3,1,0,7,0,0,0,9,5,0,10,6,2] [] Required := by
  refine priced 10001 [(148,p 0x366a9235482a9a6414834618830c2),(667,p 0x366a922d482a9a239482c518828c2),(370,p 0x1529492679a294824418820c2),(74,p 0x1e318c)] ?_
  decide +kernel

theorem step22283 : Forces 14 118 10 [3,1,0,7,0,0,0,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step41743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41744⟩, True.intro⟩, step41745⟩, step41746⟩, step41747⟩, True.intro⟩, True.intro⟩, step41748⟩, step41749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22284 : Forces 14 118 10 [3,1,0,7,0,0,0,0,5,9,0,6,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab50d5a4baa9a2394834518828c2),(1,p 0x6cd5a8aa689e314824418820c2)] ?_
  decide +kernel

theorem step22285 : Forces 14 118 10 [3,1,0,7,0,0,0,0,5,0,9,6,2] [] Required := by
  refine priced 33 [(3,p 0x6cd524ba699e39482c518828c2),(1,p 0x5ca5249a679a314824418820c2),(2,p 0x2279a294a),(3,p 0x89e318c)] ?_
  decide +kernel

theorem step12072 : Forces 14 118 9 [3,1,0,7,0,0,0,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step22278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22279⟩, True.intro⟩, step22280⟩, step22281⟩, step22282⟩, step22283⟩, True.intro⟩, step22284⟩, step22285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5202 : Forces 14 118 8 [3,1,0,7,0,0,0,0,5,0,0,6,2] [] Required := by
  refine advance 11 13 ?_ step12072
  decide +kernel

theorem step5203 : Forces 14 118 8 [3,1,0,0,7,0,0,0,5,0,0,6,2] [] Required := by
  refine priced 10001 [(286,p 0x1b6cd524baa992628f34618828c2),(285,p 0x1b6cd524baa990628f2c518828c2),(286,p 0x1b6cd524aa6990628d2c518828c2),(572,p 0x1b54a5249a278c628b1c318818c2)] ?_
  decide +kernel

end Pure14L118
