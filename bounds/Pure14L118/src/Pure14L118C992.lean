import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22375 : Forces 14 118 10 [3,1,0,6,0,0,0,0,8,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa9a2394834518828c2),(2,p 0x1b6ca524aa689e314824418820c2),(2,p 0x1b294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step22376 : Forces 14 118 10 [3,1,9,6,0,0,0,0,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925d54d11ca40c51852882942),(2,p 0x1b6ca524aa689e3148),(2,p 0x1b294a2689e314a)] ?_
  decide +kernel

theorem step22377 : Forces 14 118 10 [3,1,0,6,9,0,0,0,8,0,0,5,2] [] Required := by
  refine priced 4999 [(345,p 0xdb66a925d54c8314398834518828c2),(172,p 0xdb65a9255344731439882c518828c2),(345,p 0xb5ac89e318c)] ?_
  decide +kernel

theorem step41981 : Forces 14 118 11 [3,1,0,6,0,9,0,0,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step41982 : Forces 14 118 11 [3,1,10,6,0,9,0,0,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492ea9273111ca40c51852882942),(2,p 0xdb6529255320e61e3148),(2,p 0xd94a513447398314a)] ?_
  decide +kernel

theorem step41983 : Forces 14 118 11 [3,1,0,6,10,9,0,0,8,0,0,5,2] [] Required := by
  refine priced 9995 [(312,p 0x6db35492ea92730939439c834618830c2),(313,p 0x6db35492ea92730839439c834518828c2),(312,p 0x6db35492e992730839439c834518828c2),(625,p 0xb5ac4210)] ?_
  decide +kernel

theorem step80288 : Forces 14 118 12 [3,1,0,6,0,9,10,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step80289 : Forces 14 118 12 [3,1,11,6,0,9,10,0,8,0,0,5,2] [] Required := by
  refine priced 10001 [(81,p 0x36d9aa49729071483131ca40c51862883142),(806,p 0x36d9aa495290712830f1ca40a51852882942),(323,p 0x6d52949264a0e21061a2948),(322,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step80290 : Forces 14 118 12 [3,1,0,6,11,9,10,0,8,0,0,5,2] [] Required := by
  refine priced 42 [(1,p 0x1b6cd524b948389418420a34618830c2),(2,p 0x1b6cd524b948389418420a34518828c2),(1,p 0x1b6cd524a928389418420a34518828c2)] ?_
  decide +kernel

theorem step80291 : Forces 14 118 12 [3,1,0,6,0,9,10,11,8,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step80292 : Forces 14 118 12 [3,1,0,6,0,9,10,0,8,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step128353 : Forces 14 118 13 [3,1,0,6,0,9,10,0,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step128354 : Forces 14 118 13 [3,1,12,6,0,9,10,0,8,0,11,5,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step128355 : Forces 14 118 13 [3,1,0,6,12,9,10,0,8,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step158462 : Forces 14 118 14 [3,1,0,6,0,9,10,12,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158463 : Forces 14 118 14 [3,1,13,6,0,9,10,12,8,0,11,5,2] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step158464 : Forces 14 118 14 [3,1,0,6,13,9,10,12,8,0,11,5,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step158465 : Forces 14 118 14 [3,1,0,6,0,9,10,12,8,13,11,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step128356 : Forces 14 118 13 [3,1,0,6,0,9,10,12,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step158462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158463⟩, True.intro⟩, step158464⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158465⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128357 : Forces 14 118 13 [3,1,0,6,0,9,10,0,8,12,11,5,2] [] Required := by
  refine priced 10000 [(175,p 0x2e520e250622414834518828c2),(351,p 0x2e520e250622394834518828c2),(176,p 0x2a4a0e25061e39482c518828c2),(351,p 0x2a4a0e21061e314824418820c2),(175,p 0x264a0e21061a314824418820c2),(351,p 0x4210)] ?_
  decide +kernel

theorem step80293 : Forces 14 118 12 [3,1,0,6,0,9,10,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step128353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128354⟩, True.intro⟩, step128355⟩, True.intro⟩, True.intro⟩, step128356⟩, True.intro⟩, step128357⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41984 : Forces 14 118 11 [3,1,0,6,0,9,10,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step80288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80289⟩, True.intro⟩, step80290⟩, True.intro⟩, True.intro⟩, step80291⟩, True.intro⟩, step80292⟩, step80293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80294 : Forces 14 118 12 [3,1,0,6,0,9,0,10,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step80295 : Forces 14 118 12 [3,1,11,6,0,9,0,10,8,0,0,5,2] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step80296 : Forces 14 118 12 [3,1,0,6,11,9,0,10,8,0,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0x36d9aa48b520a92730939441c834618830c2),(454,p 0x36d9aa48b520a92730839439c834518828c2)] ?_
  decide +kernel

theorem step128358 : Forces 14 118 13 [3,1,0,6,0,9,11,10,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step128359 : Forces 14 118 13 [3,1,12,6,0,9,11,10,8,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step128360 : Forces 14 118 13 [3,1,0,6,12,9,11,10,8,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step128361 : Forces 14 118 13 [3,1,0,6,0,9,11,10,8,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step158466 : Forces 14 118 14 [3,1,0,6,0,9,11,10,8,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158467 : Forces 14 118 14 [3,1,13,6,0,9,11,10,8,0,12,5,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step158468 : Forces 14 118 14 [3,1,0,6,13,9,11,10,8,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step158469 : Forces 14 118 14 [3,1,0,6,0,9,11,10,8,13,12,5,2] [] Required := by
  refine collision 5 8 9 12 30 ?_
  decide +kernel

theorem step128362 : Forces 14 118 13 [3,1,0,6,0,9,11,10,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step158466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158467⟩, True.intro⟩, step158468⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158469⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80297 : Forces 14 118 12 [3,1,0,6,0,9,11,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step128358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128359⟩, True.intro⟩, step128360⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128361⟩, step128362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80298 : Forces 14 118 12 [3,1,0,6,0,9,0,10,8,11,0,5,2] [] Required := by
  refine priced 102 [(7,p 0x366ad435691ab41528e622394834618830c2),(2,p 0x1b356a16b49320e61a314824418820c2),(1,p 0xd96b51120e61a294824418820c2)] ?_
  decide +kernel

theorem step80299 : Forces 14 118 12 [3,1,0,6,0,9,0,10,8,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step41985 : Forces 14 118 11 [3,1,0,6,0,9,0,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step80294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80295⟩, True.intro⟩, step80296⟩, True.intro⟩, step80297⟩, True.intro⟩, True.intro⟩, step80298⟩, step80299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41986 : Forces 14 118 11 [3,1,0,6,0,9,0,0,8,10,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a86ad25d524e622394834518828c2),(1,p 0x366ad455320e61e314824418820c2)] ?_
  decide +kernel

theorem step80300 : Forces 14 118 12 [3,1,0,6,0,9,0,0,8,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step80301 : Forces 14 118 12 [3,1,11,6,0,9,0,0,8,0,10,5,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step80302 : Forces 14 118 12 [3,1,0,6,11,9,0,0,8,0,10,5,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step80303 : Forces 14 118 12 [3,1,0,6,0,9,11,0,8,0,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e25061e39482c518828c2)] ?_
  decide +kernel

theorem step128363 : Forces 14 118 13 [3,1,0,6,0,9,0,11,8,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step128364 : Forces 14 118 13 [3,1,12,6,0,9,0,11,8,0,10,5,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step128365 : Forces 14 118 13 [3,1,0,6,12,9,0,11,8,0,10,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9aa48c520a92730839441c834618830c2)] ?_
  decide +kernel

theorem step158470 : Forces 14 118 14 [3,1,0,6,0,9,12,11,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158471 : Forces 14 118 14 [3,1,13,6,0,9,12,11,8,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step158472 : Forces 14 118 14 [3,1,0,6,13,9,12,11,8,0,10,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step158473 : Forces 14 118 14 [3,1,0,6,0,9,12,11,8,13,10,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step128366 : Forces 14 118 13 [3,1,0,6,0,9,12,11,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step158470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158471⟩, True.intro⟩, step158472⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128367 : Forces 14 118 13 [3,1,0,6,0,9,0,11,8,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step80304 : Forces 14 118 12 [3,1,0,6,0,9,0,11,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step128363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128364⟩, True.intro⟩, step128365⟩, True.intro⟩, step128366⟩, True.intro⟩, True.intro⟩, step128367⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80305 : Forces 14 118 12 [3,1,0,6,0,9,0,0,8,11,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step41987 : Forces 14 118 11 [3,1,0,6,0,9,0,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step80300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80301⟩, True.intro⟩, step80302⟩, True.intro⟩, step80303⟩, step80304⟩, True.intro⟩, step80305⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22378 : Forces 14 118 10 [3,1,0,6,0,9,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step41981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41982⟩, True.intro⟩, step41983⟩, True.intro⟩, step41984⟩, step41985⟩, True.intro⟩, step41986⟩, step41987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41988 : Forces 14 118 11 [3,1,0,6,0,0,9,0,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step41989 : Forces 14 118 11 [3,1,10,6,0,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4d11ca40c51852882942),(2,p 0xdb6529254941c89e3148),(2,p 0xd94a51321071e314a)] ?_
  decide +kernel

theorem step41990 : Forces 14 118 11 [3,1,0,6,10,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x6db35492e520e4c8314398834518828c2),(527,p 0x6db31492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step80306 : Forces 14 118 12 [3,1,0,6,0,10,9,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step80307 : Forces 14 118 12 [3,1,11,6,0,10,9,0,8,0,0,5,2] [] Required := by
  refine priced 10001 [(81,p 0x36d9aa49729071483131ca40c51862883142),(806,p 0x36d9aa495290712830f1ca40a51852882942),(323,p 0x6d52949264a0e21061a2948),(322,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step80308 : Forces 14 118 12 [3,1,0,6,11,10,9,0,8,0,0,5,2] [] Required := by
  refine priced 42 [(1,p 0x1b6cd524b948389418420a34618830c2),(2,p 0x1b6cd524b948389418420a34518828c2),(1,p 0x1b6cd524a928389418420a34518828c2)] ?_
  decide +kernel

theorem step80309 : Forces 14 118 12 [3,1,0,6,0,10,9,11,8,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step80310 : Forces 14 118 12 [3,1,0,6,0,10,9,0,8,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step128368 : Forces 14 118 13 [3,1,0,6,0,10,9,0,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step128369 : Forces 14 118 13 [3,1,12,6,0,10,9,0,8,0,11,5,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step128370 : Forces 14 118 13 [3,1,0,6,12,10,9,0,8,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step158474 : Forces 14 118 14 [3,1,0,6,0,10,9,12,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158475 : Forces 14 118 14 [3,1,13,6,0,10,9,12,8,0,11,5,2] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step158476 : Forces 14 118 14 [3,1,0,6,13,10,9,12,8,0,11,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step158477 : Forces 14 118 14 [3,1,0,6,0,10,9,12,8,13,11,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step128371 : Forces 14 118 13 [3,1,0,6,0,10,9,12,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step158474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158475⟩, True.intro⟩, step158476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158477⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128372 : Forces 14 118 13 [3,1,0,6,0,10,9,0,8,12,11,5,2] [] Required := by
  refine priced 10000 [(175,p 0x2e520e250622414834518828c2),(351,p 0x2e520e250622394834518828c2),(176,p 0x2a4a0e25061e39482c518828c2),(351,p 0x2a4a0e21061e314824418820c2),(175,p 0x264a0e21061a314824418820c2),(351,p 0x4210)] ?_
  decide +kernel

theorem step80311 : Forces 14 118 12 [3,1,0,6,0,10,9,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step128368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128369⟩, True.intro⟩, step128370⟩, True.intro⟩, True.intro⟩, step128371⟩, True.intro⟩, step128372⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41991 : Forces 14 118 11 [3,1,0,6,0,10,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step80306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80307⟩, True.intro⟩, step80308⟩, True.intro⟩, True.intro⟩, step80309⟩, True.intro⟩, step80310⟩, step80311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80312 : Forces 14 118 12 [3,1,0,6,0,0,9,10,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step80313 : Forces 14 118 12 [3,1,11,6,0,0,9,10,8,0,0,5,2] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step80314 : Forces 14 118 12 [3,1,0,6,11,0,9,10,8,0,0,5,2] [] Required := by
  refine priced 10000 [(741,p 0x36d9aa48a520528e4c831439882c518828c2),(370,p 0x1b6cb52452904c831439882c518828c2)] ?_
  decide +kernel

theorem step128373 : Forces 14 118 13 [3,1,0,6,0,11,9,10,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step128374 : Forces 14 118 13 [3,1,12,6,0,11,9,10,8,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step128375 : Forces 14 118 13 [3,1,0,6,12,11,9,10,8,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step128376 : Forces 14 118 13 [3,1,0,6,0,11,9,10,8,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step128377 : Forces 14 118 13 [3,1,0,6,0,11,9,10,8,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step80315 : Forces 14 118 12 [3,1,0,6,0,11,9,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step128373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128374⟩, True.intro⟩, step128375⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128376⟩, step128377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80316 : Forces 14 118 12 [3,1,0,6,0,0,9,10,8,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step80317 : Forces 14 118 12 [3,1,0,6,0,0,9,10,8,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step41992 : Forces 14 118 11 [3,1,0,6,0,0,9,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step80312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80313⟩, True.intro⟩, step80314⟩, step80315⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80316⟩, step80317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41993 : Forces 14 118 11 [3,1,0,6,0,0,9,0,8,10,0,5,2] [] Required := by
  refine priced 4999 [(345,p 0x6cd5a86ad25ca41c9a2394834518828c2),(172,p 0x6cd5a86ad254a41c99e31482c518820c2)] ?_
  decide +kernel

theorem step80318 : Forces 14 118 12 [3,1,0,6,0,0,9,0,8,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step80319 : Forces 14 118 12 [3,1,11,6,0,0,9,0,8,0,10,5,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step80320 : Forces 14 118 12 [3,1,0,6,11,0,9,0,8,0,10,5,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step80321 : Forces 14 118 12 [3,1,0,6,0,11,9,0,8,0,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e25061e39482c518828c2)] ?_
  decide +kernel

theorem step128378 : Forces 14 118 13 [3,1,0,6,0,0,9,11,8,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step128379 : Forces 14 118 13 [3,1,12,6,0,0,9,11,8,0,10,5,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step128380 : Forces 14 118 13 [3,1,0,6,12,0,9,11,8,0,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd52452904c831439882c518828c2)] ?_
  decide +kernel

theorem step158478 : Forces 14 118 14 [3,1,0,6,0,12,9,11,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158479 : Forces 14 118 14 [3,1,13,6,0,12,9,11,8,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step158480 : Forces 14 118 14 [3,1,0,6,13,12,9,11,8,0,10,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step158481 : Forces 14 118 14 [3,1,0,6,0,12,9,11,8,13,10,5,2] [] Required := by
  refine collision 6 9 9 12 28 ?_
  decide +kernel

theorem step128381 : Forces 14 118 13 [3,1,0,6,0,12,9,11,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step158478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158479⟩, True.intro⟩, step158480⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158481⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128382 : Forces 14 118 13 [3,1,0,6,0,0,9,11,8,12,10,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step80322 : Forces 14 118 12 [3,1,0,6,0,0,9,11,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step128378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128379⟩, True.intro⟩, step128380⟩, step128381⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128382⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80323 : Forces 14 118 12 [3,1,0,6,0,0,9,0,8,11,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step41994 : Forces 14 118 11 [3,1,0,6,0,0,9,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step80318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80319⟩, True.intro⟩, step80320⟩, step80321⟩, True.intro⟩, step80322⟩, True.intro⟩, step80323⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22379 : Forces 14 118 10 [3,1,0,6,0,0,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step41988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41989⟩, True.intro⟩, step41990⟩, step41991⟩, True.intro⟩, step41992⟩, True.intro⟩, step41993⟩, step41994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41995 : Forces 14 118 11 [3,1,0,6,0,0,0,9,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step41996 : Forces 14 118 11 [3,1,10,6,0,0,0,9,8,0,0,5,2] [] Required := by
  refine collision 1 4 7 9 17 ?_
  decide +kernel

theorem step41997 : Forces 14 118 11 [3,1,0,6,10,0,0,9,8,0,0,5,2] [] Required := by
  refine priced 9999 [(513,p 0x6db35491aa4154c9314418834618830c2),(85,p 0x6db354916a4154c831439882c518828c2),(342,p 0x6db2d4914a41344731431882c518828c2),(598,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step80324 : Forces 14 118 12 [3,1,0,6,0,10,0,9,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step80325 : Forces 14 118 12 [3,1,11,6,0,10,0,9,8,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step80326 : Forces 14 118 12 [3,1,0,6,11,10,0,9,8,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step128383 : Forces 14 118 13 [3,1,0,6,0,10,11,9,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step128384 : Forces 14 118 13 [3,1,12,6,0,10,11,9,8,0,0,5,2] [] Required := by
  refine priced 10003 [(159,p 0x1b6cd5246a90294714a31320a40c51862883142),(476,p 0xdb66a92354814a3911ca40c51852882942),(794,p 0x6d529491a2948)] ?_
  decide +kernel

theorem step128385 : Forces 14 118 13 [3,1,0,6,12,10,11,9,8,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step128386 : Forces 14 118 13 [3,1,0,6,0,10,11,9,8,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step128387 : Forces 14 118 13 [3,1,0,6,0,10,11,9,8,0,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step80327 : Forces 14 118 12 [3,1,0,6,0,10,11,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step128383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128384⟩, True.intro⟩, step128385⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128386⟩, step128387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80328 : Forces 14 118 12 [3,1,0,6,0,10,0,9,8,11,0,5,2] [] Required := by
  refine priced 102 [(7,p 0x366ad435691ab41528e622394834618830c2),(2,p 0x1b356a16b49320e61a314824418820c2),(1,p 0xd96b51120e61a294824418820c2)] ?_
  decide +kernel

theorem step128388 : Forces 14 118 13 [3,1,0,6,0,10,0,9,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step128389 : Forces 14 118 13 [3,1,12,6,0,10,0,9,8,0,11,5,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step128390 : Forces 14 118 13 [3,1,0,6,12,10,0,9,8,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step158482 : Forces 14 118 14 [3,1,0,6,0,10,12,9,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158483 : Forces 14 118 14 [3,1,13,6,0,10,12,9,8,0,11,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step158484 : Forces 14 118 14 [3,1,0,6,13,10,12,9,8,0,11,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step158485 : Forces 14 118 14 [3,1,0,6,0,10,12,9,8,13,11,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step128391 : Forces 14 118 13 [3,1,0,6,0,10,12,9,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step158482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158483⟩, True.intro⟩, step158484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158485⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128392 : Forces 14 118 13 [3,1,0,6,0,10,0,9,8,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step80329 : Forces 14 118 12 [3,1,0,6,0,10,0,9,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step128388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128389⟩, True.intro⟩, step128390⟩, True.intro⟩, step128391⟩, True.intro⟩, True.intro⟩, step128392⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41998 : Forces 14 118 11 [3,1,0,6,0,10,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step80324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80325⟩, True.intro⟩, step80326⟩, True.intro⟩, step80327⟩, True.intro⟩, True.intro⟩, step80328⟩, step80329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80330 : Forces 14 118 12 [3,1,0,6,0,0,10,9,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step80331 : Forces 14 118 12 [3,1,11,6,0,0,10,9,8,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step80332 : Forces 14 118 12 [3,1,0,6,11,0,10,9,8,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step128393 : Forces 14 118 13 [3,1,0,6,0,11,10,9,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step128394 : Forces 14 118 13 [3,1,12,6,0,11,10,9,8,0,0,5,2] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step128395 : Forces 14 118 13 [3,1,0,6,12,11,10,9,8,0,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0x36d9aa48b520528e34618830c2),(454,p 0x36d9aa48b520528e34518828c2)] ?_
  decide +kernel

theorem step128396 : Forces 14 118 13 [3,1,0,6,0,11,10,9,8,12,0,5,2] [] Required := by
  refine priced 9999 [(694,p 0x6cd5a86ad22d682239482c518828c2),(139,p 0x366ad42d692239482c518828c2),(417,p 0x1b316a1a314824418820c2)] ?_
  decide +kernel

theorem step128397 : Forces 14 118 13 [3,1,0,6,0,11,10,9,8,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step80333 : Forces 14 118 12 [3,1,0,6,0,11,10,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step128393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128394⟩, True.intro⟩, step128395⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128396⟩, step128397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80334 : Forces 14 118 12 [3,1,0,6,0,0,10,9,8,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step128398 : Forces 14 118 13 [3,1,0,6,0,0,10,9,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step128399 : Forces 14 118 13 [3,1,12,6,0,0,10,9,8,0,11,5,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step128400 : Forces 14 118 13 [3,1,0,6,12,0,10,9,8,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step158486 : Forces 14 118 14 [3,1,0,6,0,12,10,9,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158487 : Forces 14 118 14 [3,1,13,6,0,12,10,9,8,0,11,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step158488 : Forces 14 118 14 [3,1,0,6,13,12,10,9,8,0,11,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step158489 : Forces 14 118 14 [3,1,0,6,0,12,10,9,8,13,11,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step128401 : Forces 14 118 13 [3,1,0,6,0,12,10,9,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step158486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158487⟩, True.intro⟩, step158488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158489⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128402 : Forces 14 118 13 [3,1,0,6,0,0,10,9,8,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step80335 : Forces 14 118 12 [3,1,0,6,0,0,10,9,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step128398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128399⟩, True.intro⟩, step128400⟩, step128401⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128402⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41999 : Forces 14 118 11 [3,1,0,6,0,0,10,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step80330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80331⟩, True.intro⟩, step80332⟩, step80333⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80334⟩, step80335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42000 : Forces 14 118 11 [3,1,0,6,0,0,0,9,8,10,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a86ad22d682a9a2394834518828c2),(1,p 0x1b356a2689e314824418820c2)] ?_
  decide +kernel

theorem step42001 : Forces 14 118 11 [3,1,0,6,0,0,0,9,8,0,10,5,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step22380 : Forces 14 118 10 [3,1,0,6,0,0,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step41995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41996⟩, True.intro⟩, step41997⟩, step41998⟩, step41999⟩, True.intro⟩, True.intro⟩, step42000⟩, step42001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22381 : Forces 14 118 10 [3,1,0,6,0,0,0,0,8,9,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab50d5a4baa9a2394834518828c2),(1,p 0x6cd5a8aa689e314824418820c2)] ?_
  decide +kernel

theorem step42002 : Forces 14 118 11 [3,1,0,6,0,0,0,0,8,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa9a2394834518828c2),(2,p 0x6ca524aa689e314824418820c2),(2,p 0x294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step42003 : Forces 14 118 11 [3,1,10,6,0,0,0,0,8,0,9,5,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step42004 : Forces 14 118 11 [3,1,0,6,10,0,0,0,8,0,9,5,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step42005 : Forces 14 118 11 [3,1,0,6,0,10,0,0,8,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x366a9255324e61e39482c518828c2),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step42006 : Forces 14 118 11 [3,1,0,6,0,0,10,0,8,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c99e39482c518828c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step80336 : Forces 14 118 12 [3,1,0,6,0,0,0,10,8,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step80337 : Forces 14 118 12 [3,1,11,6,0,0,0,10,8,0,9,5,2] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step80338 : Forces 14 118 12 [3,1,0,6,11,0,0,10,8,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x1b354914a4134c731439882c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step128403 : Forces 14 118 13 [3,1,0,6,0,11,0,10,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step128404 : Forces 14 118 13 [3,1,12,6,0,11,0,10,8,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step128405 : Forces 14 118 13 [3,1,0,6,12,11,0,10,8,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step158490 : Forces 14 118 14 [3,1,0,6,0,11,12,10,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158491 : Forces 14 118 14 [3,1,13,6,0,11,12,10,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step158492 : Forces 14 118 14 [3,1,0,6,13,11,12,10,8,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step158493 : Forces 14 118 14 [3,1,0,6,0,11,12,10,8,13,9,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step128406 : Forces 14 118 13 [3,1,0,6,0,11,12,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step158490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158491⟩, True.intro⟩, step158492⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158493⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128407 : Forces 14 118 13 [3,1,0,6,0,11,0,10,8,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step80339 : Forces 14 118 12 [3,1,0,6,0,11,0,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step128403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128404⟩, True.intro⟩, step128405⟩, True.intro⟩, step128406⟩, True.intro⟩, True.intro⟩, step128407⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128408 : Forces 14 118 13 [3,1,0,6,0,0,11,10,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step128409 : Forces 14 118 13 [3,1,12,6,0,0,11,10,8,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step128410 : Forces 14 118 13 [3,1,0,6,12,0,11,10,8,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step158494 : Forces 14 118 14 [3,1,0,6,0,12,11,10,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158495 : Forces 14 118 14 [3,1,13,6,0,12,11,10,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step180257 : Forces 14 118 16 [3,1,0,6,13,12,11,10,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180258 : Forces 14 118 16 [3,1,15,6,13,12,11,10,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step180259 : Forces 14 118 16 [3,1,0,6,13,12,11,10,8,15,9,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step172544 : Forces 14 118 15 [3,1,0,6,13,12,11,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step180257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180258⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180259⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158496 : Forces 14 118 14 [3,1,0,6,13,12,11,10,8,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step172544
  decide +kernel

theorem step158497 : Forces 14 118 14 [3,1,0,6,0,12,11,10,8,13,9,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step128411 : Forces 14 118 13 [3,1,0,6,0,12,11,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step158494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158495⟩, True.intro⟩, step158496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158497⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128412 : Forces 14 118 13 [3,1,0,6,0,0,11,10,8,12,9,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step80340 : Forces 14 118 12 [3,1,0,6,0,0,11,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step128408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128409⟩, True.intro⟩, step128410⟩, step128411⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128412⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80341 : Forces 14 118 12 [3,1,0,6,0,0,0,10,8,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step42007 : Forces 14 118 11 [3,1,0,6,0,0,0,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step80336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80337⟩, True.intro⟩, step80338⟩, step80339⟩, step80340⟩, True.intro⟩, True.intro⟩, step80341⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42008 : Forces 14 118 11 [3,1,0,6,0,0,0,0,8,10,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xbaa9a2394834518828c2),(2,p 0xaa689e314824418820c2),(2,p 0x2689e314a1c318818c2)] ?_
  decide +kernel

theorem step22382 : Forces 14 118 10 [3,1,0,6,0,0,0,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step42002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42003⟩, True.intro⟩, step42004⟩, step42005⟩, step42006⟩, step42007⟩, True.intro⟩, step42008⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12119 : Forces 14 118 9 [3,1,0,6,0,0,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step22375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22376⟩, True.intro⟩, step22377⟩, step22378⟩, step22379⟩, step22380⟩, True.intro⟩, step22381⟩, step22382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12120 : Forces 14 118 9 [3,1,0,6,0,0,0,0,0,8,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x1b356a36baa9a2394834518828c2),(1,p 0x1b356a2aaa689e314824418820c2)] ?_
  decide +kernel

end Pure14L118
