import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5541 : Forces 14 118 9 [1,2,0,6,0,0,0,0,7,0,0,5,4] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa9a2394834518828c2),(2,p 0x1b6ca524aa689e314824418820c2),(2,p 0x1b294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step5542 : Forces 14 118 9 [1,2,8,6,0,0,0,0,7,0,0,5,4] [] Required := by
  refine priced 58 [(4,p 0xdb66a925d54d11ca40c51852882942),(2,p 0x1b6ca524aa689e3148),(2,p 0x1b294a2689e314a)] ?_
  decide +kernel

theorem step5543 : Forces 14 118 9 [1,2,0,6,8,0,0,0,7,0,0,5,4] [] Required := by
  refine priced 84 [(1,p 0xdb66a925d54c8314418834618828c2),(6,p 0xdb66a925d54c8314398834518828c2),(1,p 0xdb65a924d3448314398834518828c2),(1,p 0x1b294a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step22744 : Forces 14 118 11 [1,2,0,6,0,8,0,0,7,0,0,5,4] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step22745 : Forces 14 118 11 [1,2,10,6,0,8,0,0,7,0,0,5,4] [] Required := by
  refine priced 58 [(4,p 0x6db35492ea9273111ca40c51852882942),(2,p 0xdb6529255320e61e3148),(2,p 0xd94a513447398314a)] ?_
  decide +kernel

theorem step22746 : Forces 14 118 11 [1,2,0,6,10,8,0,0,7,0,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x6db35492a992730839439c82c518828c2)] ?_
  decide +kernel

theorem step43170 : Forces 14 118 12 [1,2,0,6,0,8,10,0,7,0,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step43171 : Forces 14 118 12 [1,2,11,6,0,8,10,0,7,0,0,5,4] [] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step43172 : Forces 14 118 12 [1,2,0,6,11,8,10,0,7,0,0,5,4] [] Required := by
  refine priced 10004 [(732,p 0x1b6cd524a948389418420a2c518828c2),(244,p 0x1b6cd524a928389418420a2c518828c2),(244,p 0x6d52949264a0e24418818c2),(487,p 0xb5ac4210)] ?_
  decide +kernel

theorem step43173 : Forces 14 118 12 [1,2,0,6,0,8,10,11,7,0,0,5,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step43174 : Forces 14 118 12 [1,2,0,6,0,8,10,0,7,11,0,5,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step82433 : Forces 14 118 13 [1,2,0,6,0,8,10,0,7,0,11,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step82434 : Forces 14 118 13 [1,2,12,6,0,8,10,0,7,0,11,5,4] [] Required := by
  refine collision 1 4 10 13 20 ?_
  decide +kernel

theorem step82435 : Forces 14 118 13 [1,2,0,6,12,8,10,0,7,0,11,5,4] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step130734 : Forces 14 118 14 [1,2,0,6,0,8,10,12,7,0,11,5,4] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step130735 : Forces 14 118 14 [1,2,13,6,0,8,10,12,7,0,11,5,4] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step130736 : Forces 14 118 14 [1,2,0,6,13,8,10,12,7,0,11,5,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step130737 : Forces 14 118 14 [1,2,0,6,0,8,10,12,7,13,11,5,4] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step82436 : Forces 14 118 13 [1,2,0,6,0,8,10,12,7,0,11,5,4] [] Required := by
  refine splitGap ?_ step130734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130735⟩, True.intro⟩, step130736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130737⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82437 : Forces 14 118 13 [1,2,0,6,0,8,10,0,7,12,11,5,4] [] Required := by
  refine priced 10003 [(526,p 0x2e520e250622394834518828c2),(527,p 0x2a520e25061e31482c518828c2)] ?_
  decide +kernel

theorem step43175 : Forces 14 118 12 [1,2,0,6,0,8,10,0,7,0,11,5,4] [] Required := by
  refine splitGap ?_ step82433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82434⟩, True.intro⟩, step82435⟩, True.intro⟩, True.intro⟩, step82436⟩, True.intro⟩, step82437⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22747 : Forces 14 118 11 [1,2,0,6,0,8,10,0,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step43170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43171⟩, True.intro⟩, step43172⟩, True.intro⟩, True.intro⟩, step43173⟩, True.intro⟩, step43174⟩, step43175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43176 : Forces 14 118 12 [1,2,0,6,0,8,0,10,7,0,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step43177 : Forces 14 118 12 [1,2,11,6,0,8,0,10,7,0,0,5,4] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step43178 : Forces 14 118 12 [1,2,0,6,11,8,0,10,7,0,0,5,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step82438 : Forces 14 118 13 [1,2,0,6,0,8,11,10,7,0,0,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step82439 : Forces 14 118 13 [1,2,12,6,0,8,11,10,7,0,0,5,4] [] Required := by
  refine collision 0 4 6 8 21 ?_
  decide +kernel

theorem step82440 : Forces 14 118 13 [1,2,0,6,12,8,11,10,7,0,0,5,4] [] Required := by
  refine priced 20 [(1,p 0x36d9aa48b520528e34618828c2),(1,p 0x1b6cd52452902c518828c2)] ?_
  decide +kernel

theorem step82441 : Forces 14 118 13 [1,2,0,6,0,8,11,10,7,12,0,5,4] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step82442 : Forces 14 118 13 [1,2,0,6,0,8,11,10,7,0,12,5,4] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step43179 : Forces 14 118 12 [1,2,0,6,0,8,11,10,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step82438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82439⟩, True.intro⟩, step82440⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82441⟩, step82442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43180 : Forces 14 118 12 [1,2,0,6,0,8,0,10,7,11,0,5,4] [] Required := by
  refine priced 10003 [(526,p 0x366ad4356916b41524e622394834518828c2),(527,p 0x1b356a1ab49524e61e31482c518828c2)] ?_
  decide +kernel

theorem step82443 : Forces 14 118 13 [1,2,0,6,0,8,0,10,7,0,11,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step82444 : Forces 14 118 13 [1,2,12,6,0,8,0,10,7,0,11,5,4] [] Required := by
  refine collision 1 4 10 13 20 ?_
  decide +kernel

theorem step82445 : Forces 14 118 13 [1,2,0,6,12,8,0,10,7,0,11,5,4] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step82446 : Forces 14 118 13 [1,2,0,6,0,8,12,10,7,0,11,5,4] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step82447 : Forces 14 118 13 [1,2,0,6,0,8,0,10,7,12,11,5,4] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step43181 : Forces 14 118 12 [1,2,0,6,0,8,0,10,7,0,11,5,4] [] Required := by
  refine splitGap ?_ step82443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82444⟩, True.intro⟩, step82445⟩, True.intro⟩, step82446⟩, True.intro⟩, True.intro⟩, step82447⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22748 : Forces 14 118 11 [1,2,0,6,0,8,0,10,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step43176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43177⟩, True.intro⟩, step43178⟩, True.intro⟩, step43179⟩, True.intro⟩, True.intro⟩, step43180⟩, step43181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22749 : Forces 14 118 11 [1,2,0,6,0,8,0,0,7,10,0,5,4] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a86ad25d524e622394834518828c2),(527,p 0x6cd5a86ad255524e61e31482c518828c2),(526,p 0x39ce)] ?_
  decide +kernel

theorem step43182 : Forces 14 118 12 [1,2,0,6,0,8,0,0,7,0,10,5,4] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step43183 : Forces 14 118 12 [1,2,11,6,0,8,0,0,7,0,10,5,4] [] Required := by
  refine collision 1 4 10 13 19 ?_
  decide +kernel

theorem step43184 : Forces 14 118 12 [1,2,0,6,11,8,0,0,7,0,10,5,4] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step43185 : Forces 14 118 12 [1,2,0,6,0,8,11,0,7,0,10,5,4] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step82448 : Forces 14 118 13 [1,2,0,6,0,8,0,11,7,0,10,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step82449 : Forces 14 118 13 [1,2,12,6,0,8,0,11,7,0,10,5,4] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step82450 : Forces 14 118 13 [1,2,0,6,12,8,0,11,7,0,10,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step130738 : Forces 14 118 14 [1,2,0,6,0,8,12,11,7,0,10,5,4] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step130739 : Forces 14 118 14 [1,2,13,6,0,8,12,11,7,0,10,5,4] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step130740 : Forces 14 118 14 [1,2,0,6,13,8,12,11,7,0,10,5,4] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step130741 : Forces 14 118 14 [1,2,0,6,0,8,12,11,7,13,10,5,4] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step82451 : Forces 14 118 13 [1,2,0,6,0,8,12,11,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step130738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130739⟩, True.intro⟩, step130740⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130741⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82452 : Forces 14 118 13 [1,2,0,6,0,8,0,11,7,12,10,5,4] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step43186 : Forces 14 118 12 [1,2,0,6,0,8,0,11,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step82448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82449⟩, True.intro⟩, step82450⟩, True.intro⟩, step82451⟩, True.intro⟩, True.intro⟩, step82452⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43187 : Forces 14 118 12 [1,2,0,6,0,8,0,0,7,11,10,5,4] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step22750 : Forces 14 118 11 [1,2,0,6,0,8,0,0,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step43182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43183⟩, True.intro⟩, step43184⟩, True.intro⟩, step43185⟩, step43186⟩, True.intro⟩, step43187⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12399 : Forces 14 118 10 [1,2,0,6,0,8,0,0,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step22744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22745⟩, True.intro⟩, step22746⟩, True.intro⟩, step22747⟩, step22748⟩, True.intro⟩, step22749⟩, step22750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5544 : Forces 14 118 9 [1,2,0,6,0,8,0,0,7,0,0,5,4] [] Required := by
  refine advance 11 13 ?_ step12399
  decide +kernel

theorem step5545 : Forces 14 118 9 [1,2,0,6,0,0,8,0,7,0,0,5,4] [] Required := by
  refine priced 33 [(2,p 0xdb66a9254a41c9a239482c518828c2),(1,p 0xdb66a9254a41c99e39482c518828c2),(1,p 0xdae52924c941c89a314824418820c2),(2,p 0x16b588420318c)] ?_
  decide +kernel

theorem step22751 : Forces 14 118 11 [1,2,0,6,0,0,0,8,7,0,0,5,4] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step22752 : Forces 14 118 11 [1,2,10,6,0,0,0,8,7,0,0,5,4] [] Required := by
  refine priced 58 [(4,p 0x6db354916a4154d11ca40c51852882942),(2,p 0xdb6529229482689e3148),(2,p 0x6ca52889e314a)] ?_
  decide +kernel

theorem step22753 : Forces 14 118 11 [1,2,0,6,10,0,0,8,7,0,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x6db354914a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step43188 : Forces 14 118 12 [1,2,0,6,0,10,0,8,7,0,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step43189 : Forces 14 118 12 [1,2,11,6,0,10,0,8,7,0,0,5,4] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step43190 : Forces 14 118 12 [1,2,0,6,11,10,0,8,7,0,0,5,4] [] Required := by
  refine priced 10002 [(426,p 0x36d9aa48d520a92730939441c834618830c2),(283,p 0x36d9aa48b520a92730839439c82c518828c2),(142,p 0x1b6cb52452904c939841ca2c518828c2),(355,p 0x6ca52841ce1c318818c2)] ?_
  decide +kernel

theorem step43191 : Forces 14 118 12 [1,2,0,6,0,10,11,8,7,0,0,5,4] [] Required := by
  refine priced 42 [(2,p 0x36d9aa48d5205a8e294626414834618830c2),(3,p 0xdae529229481a314824418820c2)] ?_
  decide +kernel

theorem step43192 : Forces 14 118 12 [1,2,0,6,0,10,0,8,7,11,0,5,4] [] Required := by
  refine priced 10003 [(526,p 0x366ad4356916b41524e622394834518828c2),(527,p 0x1b356a1ab49524e61e31482c518828c2)] ?_
  decide +kernel

theorem step82453 : Forces 14 118 13 [1,2,0,6,0,10,0,8,7,0,11,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step82454 : Forces 14 118 13 [1,2,12,6,0,10,0,8,7,0,11,5,4] [] Required := by
  refine collision 1 4 10 13 20 ?_
  decide +kernel

theorem step82455 : Forces 14 118 13 [1,2,0,6,12,10,0,8,7,0,11,5,4] [] Required := by
  refine priced 42 [(1,p 0xd9aa48d520a92730939441c834618830c2),(1,p 0xd9aa48b520a92730939439c834618830c2),(2,p 0xd9aa48a520992730839439c82c518828c2),(1,p 0x39ce)] ?_
  decide +kernel

theorem step82456 : Forces 14 118 13 [1,2,0,6,0,10,12,8,7,0,11,5,4] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step82457 : Forces 14 118 13 [1,2,0,6,0,10,0,8,7,12,11,5,4] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step43193 : Forces 14 118 12 [1,2,0,6,0,10,0,8,7,0,11,5,4] [] Required := by
  refine splitGap ?_ step82453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82454⟩, True.intro⟩, step82455⟩, True.intro⟩, step82456⟩, True.intro⟩, True.intro⟩, step82457⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22754 : Forces 14 118 11 [1,2,0,6,0,10,0,8,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step43188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43189⟩, True.intro⟩, step43190⟩, True.intro⟩, step43191⟩, True.intro⟩, True.intro⟩, step43192⟩, step43193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22755 : Forces 14 118 11 [1,2,0,6,0,0,10,8,7,0,0,5,4] [] Required := by
  refine priced 10000 [(78,p 0x6db354918a40a51c9a6414834618830c2),(697,p 0x6db354916a40a51c9a239482c518828c2),(465,p 0x1b5ca52489a314824418820c2),(310,p 0xb5ac318c)] ?_
  decide +kernel

theorem step22756 : Forces 14 118 11 [1,2,0,6,0,0,0,8,7,10,0,5,4] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a86ad22d682a9a2394834518828c2),(527,p 0x366ad435692a99e31482c518828c2),(526,p 0x1e318c)] ?_
  decide +kernel

theorem step22757 : Forces 14 118 11 [1,2,0,6,0,0,0,8,7,0,10,5,4] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step12400 : Forces 14 118 10 [1,2,0,6,0,0,0,8,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step22751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22752⟩, True.intro⟩, step22753⟩, step22754⟩, step22755⟩, True.intro⟩, True.intro⟩, step22756⟩, step22757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5546 : Forces 14 118 9 [1,2,0,6,0,0,0,8,7,0,0,5,4] [] Required := by
  refine advance 11 13 ?_ step12400
  decide +kernel

theorem step5547 : Forces 14 118 9 [1,2,0,6,0,0,0,0,7,8,0,5,4] [] Required := by
  refine priced 16 [(1,p 0xd9ab50d5a4baa9a2394834518828c2),(1,p 0x6cd5a8aa689e314824418820c2)] ?_
  decide +kernel

theorem step5548 : Forces 14 118 9 [1,2,0,6,0,0,0,0,7,0,8,5,4] [] Required := by
  refine priced 10000 [(909,p 0x6cd524ba69a239482c518828c2),(76,p 0x5ca5249a689a294824418820c2),(227,p 0x5ca5249a279a294824418820c2),(758,p 0x89e318c)] ?_
  decide +kernel

theorem step2392 : Forces 14 118 8 [1,2,0,6,0,0,0,0,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step5541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5542⟩, True.intro⟩, step5543⟩, step5544⟩, step5545⟩, step5546⟩, True.intro⟩, step5547⟩, step5548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2393 : Forces 14 118 8 [1,2,0,6,0,0,0,0,0,7,0,5,4] [] Required := by
  refine priced 16 [(1,p 0x1b356a36baa9a2394834518828c2),(1,p 0x1b356a2aaa689e314824418820c2)] ?_
  decide +kernel

theorem step2394 : Forces 14 118 8 [1,2,0,6,0,0,0,0,0,0,7,5,4] [] Required := by
  refine priced 10001 [(667,p 0xdb6ba69a239482c518828c2),(666,p 0xdaa9a689a314824418820c2),(667,p 0x9a279a294a)] ?_
  decide +kernel

theorem step2395 : Forces 14 118 8 [1,2,0,0,6,0,0,0,0,0,0,5,4] [7] Required := by
  refine priced 58 [(4,p 0x36db6baa990628f34518828c2),(2,p 0x36daaaa688e628d24418820c2),(2,p 0x36aa69a278c62891c318818c2)] ?_
  decide +kernel

theorem step2396 : Forces 14 118 8 [1,2,7,0,6,0,0,0,0,0,0,5,4] [] Required := by
  refine collision 1 3 11 13 9 ?_
  decide +kernel

theorem step2397 : Forces 14 118 8 [1,2,0,7,6,0,0,0,0,0,0,5,4] [] Required := by
  refine priced 10003 [(44,p 0x1b6db6d54c931441883c618830c2),(233,p 0x1b6db5d54c8314418834518828c2),(407,p 0x1b6db5d54c8314398834518828c2),(73,p 0x1b6db553448314398834518828c2),(160,p 0x1b6d755344831439882c518828c2),(73,p 0x1b6d755344731439882c518828c2),(102,p 0x6d54d344631820c6),(58,p 0x356b268a2318c),(102,p 0x356b2689e318c)] ?_
  decide +kernel

theorem step5549 : Forces 14 118 9 [1,2,0,0,6,7,0,0,0,0,0,5,4] [8] Required := by
  refine priced 58 [(4,p 0x1b6db5d524e610728f34518828c2),(2,p 0x1b6d555320e60e728d24418820c2),(2,p 0xdaa9a688e73091c318818c2)] ?_
  decide +kernel

theorem step5550 : Forces 14 118 9 [1,2,8,0,6,7,0,0,0,0,0,5,4] [] Required := by
  refine priced 10001 [(224,p 0xdb6daa990730839478c41862083102),(746,p 0xdb6aa6890730739458841842082102),(373,p 0x6d555344739848841842082102),(523,p 0x6555533c73982108),(821,p 0x175534c739c2108),(522,p 0x1755344739c2108),(970,p 0x2a9a239ce),(149,p 0xaa64210)] ?_
  decide +kernel

theorem step5551 : Forces 14 118 9 [1,2,0,8,6,7,0,0,0,0,0,5,4] [] Required := by
  refine priced 10003 [(267,p 0xdb6db6a94730939441c834618830c2),(400,p 0xdb6daea92730939439c834618830c2),(266,p 0x6db55344839839ca1c318818c2),(400,p 0x36aa689e39cc1c318818c2),(134,p 0xa5284210)] ?_
  decide +kernel

theorem step5552 : Forces 14 118 9 [1,2,0,0,6,7,8,0,0,0,0,5,4] [] Required := by
  refine priced 10006 [(556,p 0xdb6dae520e290612829134618830c2),(277,p 0x6d7553210710830b1c318818c2),(834,p 0x36baa890838b1c318818c2)] ?_
  decide +kernel

theorem step22758 : Forces 14 118 11 [1,2,0,0,6,7,0,8,0,0,0,5,4] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step22759 : Forces 14 118 11 [1,2,10,0,6,7,0,8,0,0,0,5,4] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step22760 : Forces 14 118 11 [1,2,0,10,6,7,0,8,0,0,0,5,4] [] Required := by
  refine priced 40 [(2,p 0x6db6cb4a0a92730839441c834618828c2),(1,p 0x6db6cb4a0a92730839439c82c518828c2),(1,p 0x6db5ca4a0990730739439c82c518828c2),(1,p 0x16b5894a439ce)] ?_
  decide +kernel

theorem step22761 : Forces 14 118 11 [1,2,0,0,6,7,10,8,0,0,0,5,4] [] Required := by
  refine priced 10003 [(76,p 0x6db6cd4a05a4e29261492913c718838c2),(227,p 0x6db6cc4a0524e29261492913c718838c2),(76,p 0x6db6cc4a0524e292614929134618830c2),(379,p 0x1b6d5292812938d24418820c2),(757,p 0xdaea92940b1c318818c2)] ?_
  decide +kernel

theorem step22762 : Forces 14 118 11 [1,2,0,0,6,7,0,8,10,0,0,5,4] [] Required := by
  refine priced 40 [(1,p 0x6db354918a41528e612728f34618830c2),(2,p 0x6db354916a41524e612728f34618828c2),(1,p 0x36b94a4911ce60e728b1c318818c2),(1,p 0x1b54a52478e73091c318818c2)] ?_
  decide +kernel

theorem step43194 : Forces 14 118 12 [1,2,0,0,6,7,0,8,0,10,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step43195 : Forces 14 118 12 [1,2,11,0,6,7,0,8,0,10,0,5,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step43196 : Forces 14 118 12 [1,2,0,11,6,7,0,8,0,10,0,5,4] [] Required := by
  refine priced 34 [(1,p 0x366ad46cc4a0a92730839441c834618828c2),(1,p 0x366ad46cb4a0a92730839439c82c518828c2),(1,p 0x1b356a2e52504c839841ca2c518820c2),(1,p 0x1b356a2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step43197 : Forces 14 118 12 [1,2,0,0,6,7,11,8,0,10,0,5,4] [] Required := by
  refine priced 9998 [(112,p 0x366ad46cc4a0524e29261292913c718830c2),(113,p 0x366ad46cc4a0524e292612929134618830c2),(112,p 0x366ad46cb4a0524e292612929134618830c2),(337,p 0x1b356a2e5250252712930f2c518820c2),(1011,p 0x6cb5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step43198 : Forces 14 118 12 [1,2,0,0,6,7,0,8,11,10,0,5,4] [] Required := by
  refine priced 10000 [(147,p 0x366ad435691ab41528e612728f34618830c2),(588,p 0x366ad4356916b41524e612728f34618828c2),(294,p 0xd96b5111ce60e728b1c318818c2),(147,p 0x6cb5a878e730b1c318818c2),(148,p 0x6cb5a878e73091c318818c2)] ?_
  decide +kernel

theorem step43199 : Forces 14 118 12 [1,2,0,0,6,7,0,8,0,10,11,5,4] [] Required := by
  refine priced 9999 [(476,p 0xd98941524e612729134618830c2),(238,p 0xa94941120e610728d24418820c2),(953,p 0x5494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step22763 : Forces 14 118 11 [1,2,0,0,6,7,0,8,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step43194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43195⟩, step43196⟩, True.intro⟩, True.intro⟩, step43197⟩, True.intro⟩, step43198⟩, True.intro⟩, step43199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22764 : Forces 14 118 11 [1,2,0,0,6,7,0,8,0,0,10,5,4] [] Required := by
  refine priced 33 [(2,p 0x36d98941524e612729134618830c2),(2,p 0x32a9294111ce60e728b1c318818c2),(1,p 0x1525290e73891c318818c2)] ?_
  decide +kernel

theorem step12401 : Forces 14 118 10 [1,2,0,0,6,7,0,8,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step22758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22759⟩, step22760⟩, True.intro⟩, True.intro⟩, step22761⟩, True.intro⟩, step22762⟩, step22763⟩, step22764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5553 : Forces 14 118 9 [1,2,0,0,6,7,0,8,0,0,0,5,4] [] Required := by
  refine advance 11 13 ?_ step12401
  decide +kernel

theorem step5554 : Forces 14 118 9 [1,2,0,0,6,7,0,0,8,0,0,5,4] [] Required := by
  refine priced 10000 [(178,p 0xdb66a926d728e612729134618830c2),(533,p 0xdb66a925d524e612728f34618830c2),(89,p 0xdae52924d120e60e728b1c318818c2),(133,p 0xdae52924d11ce60e72891c318818c2),(134,p 0xdae52924cf1ce60e72891c318818c2),(133,p 0x6d729492678e73091c318818c2)] ?_
  decide +kernel

theorem step5555 : Forces 14 118 9 [1,2,0,0,6,7,0,0,0,8,0,5,4] [] Required := by
  refine priced 10003 [(667,p 0xd9ab51b5d524e612728f34618830c2),(666,p 0xd98b5154d11ce60e728b1c318818c2),(667,p 0x4210)] ?_
  decide +kernel

theorem step5556 : Forces 14 118 9 [1,2,0,0,6,7,0,0,0,0,8,5,4] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step2398 : Forces 14 118 8 [1,2,0,0,6,7,0,0,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step5549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5550⟩, step5551⟩, True.intro⟩, True.intro⟩, step5552⟩, step5553⟩, step5554⟩, step5555⟩, step5556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5557 : Forces 14 118 9 [1,2,0,0,6,0,7,0,0,0,0,5,4] [8] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c990628f34518828c2),(2,p 0x1b6d554941c88e628d24418820c2),(2,p 0x1b5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step5558 : Forces 14 118 9 [1,2,8,0,6,0,7,0,0,0,0,5,4] [] Required := by
  refine priced 10000 [(556,p 0xdb6caa4a0e44831468a41852082902),(555,p 0xdb6aaa4a0e44831468a41852082902),(2222,p 0x5d54c8420318c)] ?_
  decide +kernel

theorem step5559 : Forces 14 118 9 [1,2,0,8,6,0,7,0,0,0,0,5,4] [] Required := by
  refine priced 84 [(1,p 0xdb6dae520e4c8314418834618828c2),(6,p 0xdb6dae520e4c8314398834518828c2),(1,p 0xdb6ba64a0e448314398834518828c2),(1,p 0x6d54d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step5560 : Forces 14 118 9 [1,2,0,0,6,8,7,0,0,0,0,5,4] [] Required := by
  refine priced 10006 [(556,p 0xdb6dae520e290612829134618830c2),(277,p 0x6d7553210710830b1c318818c2),(834,p 0x36baa890838b1c318818c2)] ?_
  decide +kernel

theorem step22765 : Forces 14 118 11 [1,2,0,0,6,0,7,8,0,0,0,5,4] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step22766 : Forces 14 118 11 [1,2,10,0,6,0,7,8,0,0,0,5,4] [] Required := by
  refine priced 9997 [(98,p 0x6db6cb4a0524e44831468c41862082902),(98,p 0x6db6cb4a0524e44831468a41852082902),(98,p 0x6db6cb4a04a4e44831468a41852082902),(784,p 0x6db54a4a04a4e44831468a41852082902),(98,p 0x36aa64a503463142108),(2059,p 0x175494a4318c)] ?_
  decide +kernel

theorem step22767 : Forces 14 118 11 [1,2,0,10,6,0,7,8,0,0,0,5,4] [] Required := by
  refine priced 40 [(2,p 0x6db6cb4a0524e4c8314418834618828c2),(1,p 0x6db6cb4a0524e4c831439882c518828c2),(1,p 0x6db5ca4a04a4e44731439882c518828c2),(1,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step22768 : Forces 14 118 11 [1,2,0,0,6,10,7,8,0,0,0,5,4] [] Required := by
  refine priced 10003 [(76,p 0x6db6cd4a05a4e29261492913c718838c2),(227,p 0x6db6cc4a0524e29261492913c718838c2),(76,p 0x6db6cc4a0524e292614929134618830c2),(379,p 0x1b6d5292812938d24418820c2),(757,p 0xdaea92940b1c318818c2)] ?_
  decide +kernel

theorem step22769 : Forces 14 118 11 [1,2,0,0,6,0,7,8,10,0,0,5,4] [] Required := by
  refine priced 9999 [(476,p 0x6db354916a40a51c992628f2c518828c2),(476,p 0x6db314914a40a51c990628d2c518828c2),(477,p 0x6ca52878c628b1c318818c2)] ?_
  decide +kernel

theorem step43200 : Forces 14 118 12 [1,2,0,0,6,0,7,8,0,10,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step43201 : Forces 14 118 12 [1,2,11,0,6,0,7,8,0,10,0,5,4] [] Required := by
  refine priced 10003 [(526,p 0x366ad46ca4a0524e44831478a41852082902),(527,p 0x366ad45ca4a0524e44831468a41852082902),(1579,p 0x16b5894a4318c),(526,p 0x318c)] ?_
  decide +kernel

theorem step43202 : Forces 14 118 12 [1,2,0,11,6,0,7,8,0,10,0,5,4] [] Required := by
  refine priced 34 [(1,p 0x366ad46cc4a0524e4c8314418834618828c2),(1,p 0x366ad46cb4a0524e4c831439882c518828c2),(1,p 0x366ad45ca4a04a4e44831431882c518820c2),(1,p 0x366ad454a4a04a4e447314318824418820c2)] ?_
  decide +kernel

theorem step43203 : Forces 14 118 12 [1,2,0,0,6,11,7,8,0,10,0,5,4] [] Required := by
  refine priced 10003 [(417,p 0x366ad464a4a0524e252612928f2c518828c2),(833,p 0xd9ab515292812938d24418820c2),(417,p 0xd96b515252812938b1c318818c2)] ?_
  decide +kernel

theorem step43204 : Forces 14 118 12 [1,2,0,0,6,0,7,8,11,10,0,5,4] [] Required := by
  refine priced 42 [(1,p 0x1b356a1ab48d5a0a92628f34618830c2),(1,p 0x1b356a1ab48b5a0992628f34518828c2),(1,p 0x1b356a1ab48b5a0992628d2c518828c2),(1,p 0x1b356a1ab48b5a0990628d2c518828c2)] ?_
  decide +kernel

theorem step43205 : Forces 14 118 12 [1,2,0,0,6,0,7,8,0,10,11,5,4] [] Required := by
  refine priced 10003 [(290,p 0xd96940a49c990628f2c518828c2),(435,p 0xc94940a49c890628f2c518828c2),(145,p 0xc94940a49c890628d2c518828c2),(724,p 0x5494a078e628b1c318818c2)] ?_
  decide +kernel

theorem step22770 : Forces 14 118 11 [1,2,0,0,6,0,7,8,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step43200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43201⟩, step43202⟩, True.intro⟩, step43203⟩, True.intro⟩, True.intro⟩, step43204⟩, True.intro⟩, step43205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22771 : Forces 14 118 11 [1,2,0,0,6,0,7,8,0,0,10,5,4] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step12402 : Forces 14 118 10 [1,2,0,0,6,0,7,8,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step22765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22766⟩, step22767⟩, True.intro⟩, step22768⟩, True.intro⟩, True.intro⟩, step22769⟩, step22770⟩, step22771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5561 : Forces 14 118 9 [1,2,0,0,6,0,7,8,0,0,0,5,4] [] Required := by
  refine advance 11 13 ?_ step12402
  decide +kernel

theorem step5562 : Forces 14 118 9 [1,2,0,0,6,0,7,0,8,0,0,5,4] [] Required := by
  refine priced 9999 [(833,p 0xdb66a9254a41c990628f2c518828c2),(834,p 0xdaa52924c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step22772 : Forces 14 118 11 [1,2,0,0,6,0,7,0,0,8,0,5,4] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step22773 : Forces 14 118 11 [1,2,10,0,6,0,7,0,0,8,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8baa4a0e44831468a41852082902),(2,p 0x5ad64c8420318c)] ?_
  decide +kernel

theorem step22774 : Forces 14 118 11 [1,2,0,10,6,0,7,0,0,8,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8daa520e44831439882c518828c2)] ?_
  decide +kernel

theorem step22775 : Forces 14 118 11 [1,2,0,0,6,10,7,0,0,8,0,5,4] [] Required := by
  refine priced 10000 [(114,p 0x6cd5a8dae520e250610828f34518828c2),(795,p 0x6cd5a8caa520e250610828f2c518828c2),(114,p 0x3662d4553210710830b1c318818c2),(113,p 0x1b316a2a990838b1c318818c2),(228,p 0x1b2d6a2a99083891c318818c2),(113,p 0x1b2d6a2a89083891c318818c2)] ?_
  decide +kernel

theorem step43206 : Forces 14 118 12 [1,2,0,0,6,0,7,10,0,8,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step43207 : Forces 14 118 12 [1,2,11,0,6,0,7,10,0,8,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x366ad464a4a0524e44831468a41852082902),(1,p 0x5ad625291a318a)] ?_
  decide +kernel

theorem step43208 : Forces 14 118 12 [1,2,0,11,6,0,7,10,0,8,0,5,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step43209 : Forces 14 118 12 [1,2,0,0,6,11,7,10,0,8,0,5,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step43210 : Forces 14 118 12 [1,2,0,0,6,0,7,10,11,8,0,5,4] [] Required := by
  refine priced 42 [(1,p 0x1b356a1ab48d5a0a92628f34618830c2),(1,p 0x1b356a1ab48b5a0992628f34518828c2),(1,p 0x1b356a1ab48b5a0992628d2c518828c2),(1,p 0x1b356a1ab48b5a0990628d2c518828c2)] ?_
  decide +kernel

theorem step43211 : Forces 14 118 12 [1,2,0,0,6,0,7,10,0,8,11,5,4] [] Required := by
  refine priced 10003 [(290,p 0xd96940a49c990628f2c518828c2),(435,p 0xc94940a49c890628f2c518828c2),(145,p 0xc94940a49c890628d2c518828c2),(724,p 0x5494a078e628b1c318818c2)] ?_
  decide +kernel

theorem step22776 : Forces 14 118 11 [1,2,0,0,6,0,7,10,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step43206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43207⟩, step43208⟩, True.intro⟩, step43209⟩, True.intro⟩, True.intro⟩, step43210⟩, True.intro⟩, step43211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22777 : Forces 14 118 11 [1,2,0,0,6,0,7,0,10,8,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c990628d2c518828c2)] ?_
  decide +kernel

theorem step22778 : Forces 14 118 11 [1,2,0,0,6,0,7,0,0,8,10,5,4] [] Required := by
  refine priced 10000 [(500,p 0x1b5ca41c990628f34518828c2),(167,p 0x1b54941c890628f2c518828c2),(166,p 0x1954941c88e628d2c518828c2),(667,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step12403 : Forces 14 118 10 [1,2,0,0,6,0,7,0,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step22772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22773⟩, step22774⟩, True.intro⟩, step22775⟩, True.intro⟩, step22776⟩, step22777⟩, True.intro⟩, step22778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5563 : Forces 14 118 9 [1,2,0,0,6,0,7,0,0,8,0,5,4] [] Required := by
  refine advance 11 13 ?_ step12403
  decide +kernel

theorem step5564 : Forces 14 118 9 [1,2,0,0,6,0,7,0,0,0,8,5,4] [] Required := by
  refine priced 10000 [(417,p 0x6db5ca41c990628f2c518828c2),(416,p 0x6db54941c990628f2c518828c2),(834,p 0x5d34c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step2399 : Forces 14 118 8 [1,2,0,0,6,0,7,0,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step5557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5558⟩, step5559⟩, True.intro⟩, step5560⟩, True.intro⟩, step5561⟩, step5562⟩, step5563⟩, step5564⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
