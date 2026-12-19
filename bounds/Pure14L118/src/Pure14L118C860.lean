import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39240 : Forces 14 118 11 [1,6,0,0,0,9,4,0,8,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step74904 : Forces 14 118 12 [1,6,10,0,0,9,4,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step122383 : Forces 14 118 13 [1,6,10,11,0,9,4,0,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step122384 : Forces 14 118 13 [1,6,10,11,12,9,4,0,8,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step122385 : Forces 14 118 13 [1,6,10,11,0,9,4,12,8,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step171075 : Forces 14 118 15 [1,6,10,11,0,9,4,0,8,12,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step171076 : Forces 14 118 15 [1,6,10,11,14,9,4,0,8,12,0,3,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step171077 : Forces 14 118 15 [1,6,10,11,0,9,4,14,8,12,0,3,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step171078 : Forces 14 118 15 [1,6,10,11,0,9,4,0,8,12,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step155408 : Forces 14 118 14 [1,6,10,11,0,9,4,0,8,12,0,3,2] [] Required := by
  refine splitGap ?_ step171075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171076⟩, True.intro⟩, True.intro⟩, step171077⟩, True.intro⟩, True.intro⟩, step171078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122386 : Forces 14 118 13 [1,6,10,11,0,9,4,0,8,12,0,3,2] [] Required := by
  refine advance 5 7 ?_ step155408
  decide +kernel

theorem step122387 : Forces 14 118 13 [1,6,10,11,0,9,4,0,8,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step74905 : Forces 14 118 12 [1,6,10,11,0,9,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step122383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122384⟩, True.intro⟩, True.intro⟩, step122385⟩, True.intro⟩, step122386⟩, step122387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122388 : Forces 14 118 13 [1,6,10,0,11,9,4,0,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step122389 : Forces 14 118 13 [1,6,10,12,11,9,4,0,8,0,0,3,2] [] Required := by
  refine priced 10002 [(270,p 0x1b6cd524a94838a4184a0a),(90,p 0x1b6cd524a948389418420a),(541,p 0x1b6cd524a928389418420a),(631,p 0x6d5294926420e)] ?_
  decide +kernel

theorem step122390 : Forces 14 118 13 [1,6,10,0,11,9,4,12,8,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step122391 : Forces 14 118 13 [1,6,10,0,11,9,4,0,8,12,0,3,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step122392 : Forces 14 118 13 [1,6,10,0,11,9,4,0,8,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step74906 : Forces 14 118 12 [1,6,10,0,11,9,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step122388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122389⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122390⟩, True.intro⟩, step122391⟩, step122392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74907 : Forces 14 118 12 [1,6,10,0,0,9,4,11,8,0,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x17294a162108)] ?_
  decide +kernel

theorem step122393 : Forces 14 118 13 [1,6,10,0,0,9,4,0,8,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step171079 : Forces 14 118 15 [1,6,10,12,0,9,4,0,8,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step171080 : Forces 14 118 15 [1,6,10,12,14,9,4,0,8,11,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step171081 : Forces 14 118 15 [1,6,10,12,0,9,4,14,8,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step171082 : Forces 14 118 15 [1,6,10,12,0,9,4,0,8,11,14,3,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step155409 : Forces 14 118 14 [1,6,10,12,0,9,4,0,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step171079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171080⟩, True.intro⟩, True.intro⟩, step171081⟩, True.intro⟩, True.intro⟩, step171082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122394 : Forces 14 118 13 [1,6,10,12,0,9,4,0,8,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step155409
  decide +kernel

theorem step171083 : Forces 14 118 15 [1,6,10,0,12,9,4,0,8,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step171084 : Forces 14 118 15 [1,6,10,14,12,9,4,0,8,11,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step179458 : Forces 14 118 16 [1,6,10,0,12,9,4,14,8,11,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step179459 : Forces 14 118 16 [1,6,10,15,12,9,4,14,8,11,0,3,2] [] Required := by
  refine collision 2 5 6 10 37 ?_
  decide +kernel

theorem step179460 : Forces 14 118 16 [1,6,10,0,12,9,4,14,8,11,15,3,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step171085 : Forces 14 118 15 [1,6,10,0,12,9,4,14,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step179458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171086 : Forces 14 118 15 [1,6,10,0,12,9,4,0,8,11,14,3,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step155410 : Forces 14 118 14 [1,6,10,0,12,9,4,0,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step171083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171084⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171085⟩, True.intro⟩, True.intro⟩, step171086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122395 : Forces 14 118 13 [1,6,10,0,12,9,4,0,8,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step155410
  decide +kernel

theorem step122396 : Forces 14 118 13 [1,6,10,0,0,9,4,12,8,11,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step122397 : Forces 14 118 13 [1,6,10,0,0,9,4,0,8,11,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step74908 : Forces 14 118 12 [1,6,10,0,0,9,4,0,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step122393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122394⟩, step122395⟩, True.intro⟩, True.intro⟩, step122396⟩, True.intro⟩, True.intro⟩, step122397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74909 : Forces 14 118 12 [1,6,10,0,0,9,4,0,8,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step39241 : Forces 14 118 11 [1,6,10,0,0,9,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step74904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74905⟩, step74906⟩, True.intro⟩, True.intro⟩, step74907⟩, True.intro⟩, step74908⟩, step74909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74910 : Forces 14 118 12 [1,6,0,10,0,9,4,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step122398 : Forces 14 118 13 [1,6,11,10,0,9,4,0,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step122399 : Forces 14 118 13 [1,6,11,10,12,9,4,0,8,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step122400 : Forces 14 118 13 [1,6,11,10,0,9,4,12,8,0,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xdb6529229481e3148),(1,p 0x6d529491e2948)] ?_
  decide +kernel

theorem step171087 : Forces 14 118 15 [1,6,11,10,0,9,4,0,8,12,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step171088 : Forces 14 118 15 [1,6,11,10,14,9,4,0,8,12,0,3,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step171089 : Forces 14 118 15 [1,6,11,10,0,9,4,14,8,12,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step171090 : Forces 14 118 15 [1,6,11,10,0,9,4,0,8,12,14,3,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step155411 : Forces 14 118 14 [1,6,11,10,0,9,4,0,8,12,0,3,2] [] Required := by
  refine splitGap ?_ step171087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171088⟩, True.intro⟩, True.intro⟩, step171089⟩, True.intro⟩, True.intro⟩, step171090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122401 : Forces 14 118 13 [1,6,11,10,0,9,4,0,8,12,0,3,2] [] Required := by
  refine advance 5 7 ?_ step155411
  decide +kernel

theorem step122402 : Forces 14 118 13 [1,6,11,10,0,9,4,0,8,0,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step74911 : Forces 14 118 12 [1,6,11,10,0,9,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step122398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122399⟩, True.intro⟩, True.intro⟩, step122400⟩, True.intro⟩, step122401⟩, step122402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122403 : Forces 14 118 13 [1,6,0,10,11,9,4,0,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step122404 : Forces 14 118 13 [1,6,12,10,11,9,4,0,8,0,0,3,2] [] Required := by
  refine priced 10002 [(270,p 0x1b6cd524a94838a4184a0a),(90,p 0x1b6cd524a948389418420a),(541,p 0x1b6cd524a928389418420a),(631,p 0x6d5294926420e)] ?_
  decide +kernel

theorem step122405 : Forces 14 118 13 [1,6,0,10,11,9,4,12,8,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step122406 : Forces 14 118 13 [1,6,0,10,11,9,4,0,8,12,0,3,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step171091 : Forces 14 118 15 [1,6,0,10,11,9,4,0,8,0,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step171092 : Forces 14 118 15 [1,6,14,10,11,9,4,0,8,0,12,3,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step184198 : Forces 14 118 17 [1,6,0,10,11,9,4,14,8,0,12,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184199 : Forces 14 118 17 [1,6,16,10,11,9,4,14,8,0,12,3,2] [] Required := by
  refine collision 1 3 7 9 22 ?_
  decide +kernel

theorem step184200 : Forces 14 118 17 [1,6,0,10,11,9,4,14,8,16,12,3,2] [] Required := by
  refine collision 4 7 8 10 24 ?_
  decide +kernel

theorem step179461 : Forces 14 118 16 [1,6,0,10,11,9,4,14,8,0,12,3,2] [] Required := by
  refine splitGap ?_ step184198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184199⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184200⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171093 : Forces 14 118 15 [1,6,0,10,11,9,4,14,8,0,12,3,2] [] Required := by
  refine advance 10 12 ?_ step179461
  decide +kernel

theorem step171094 : Forces 14 118 15 [1,6,0,10,11,9,4,0,8,14,12,3,2] [] Required := by
  refine collision 3 7 8 11 34 ?_
  decide +kernel

theorem step155412 : Forces 14 118 14 [1,6,0,10,11,9,4,0,8,0,12,3,2] [] Required := by
  refine splitGap ?_ step171091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171092⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171093⟩, True.intro⟩, step171094⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122407 : Forces 14 118 13 [1,6,0,10,11,9,4,0,8,0,12,3,2] [] Required := by
  refine advance 5 7 ?_ step155412
  decide +kernel

theorem step74912 : Forces 14 118 12 [1,6,0,10,11,9,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step122403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122404⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122405⟩, True.intro⟩, step122406⟩, step122407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122408 : Forces 14 118 13 [1,6,0,10,0,9,4,11,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step122409 : Forces 14 118 13 [1,6,12,10,0,9,4,11,8,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step122410 : Forces 14 118 13 [1,6,0,10,12,9,4,11,8,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step122411 : Forces 14 118 13 [1,6,0,10,0,9,4,11,8,12,0,3,2] [] Required := by
  refine priced 9997 [(256,p 0x366ad435692239482c418820c2),(513,p 0x1b356a2239482c418820c2),(769,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step122412 : Forces 14 118 13 [1,6,0,10,0,9,4,11,8,0,12,3,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step74913 : Forces 14 118 12 [1,6,0,10,0,9,4,11,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step122408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122409⟩, True.intro⟩, step122410⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122411⟩, step122412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122413 : Forces 14 118 13 [1,6,0,10,0,9,4,0,8,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step122414 : Forces 14 118 13 [1,6,12,10,0,9,4,0,8,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step122415 : Forces 14 118 13 [1,6,0,10,12,9,4,0,8,11,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a4a948389418420a34518828c2),(370,p 0xd9ab50d5a4a948389418420a2c418820c2)] ?_
  decide +kernel

theorem step122416 : Forces 14 118 13 [1,6,0,10,0,9,4,12,8,11,0,3,2] [] Required := by
  refine priced 9997 [(256,p 0x366ad435692239482c418820c2),(513,p 0x1b356a2239482c418820c2),(769,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step122417 : Forces 14 118 13 [1,6,0,10,0,9,4,0,8,11,12,3,2] [] Required := by
  refine priced 10002 [(476,p 0x2a520e250622394824418820c2),(476,p 0x2a4a0e21061e394824418820c2),(238,p 0x26420e21061e394824418820c2),(477,p 0x26420e21061e314824418820c2)] ?_
  decide +kernel

theorem step74914 : Forces 14 118 12 [1,6,0,10,0,9,4,0,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step122413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122414⟩, True.intro⟩, step122415⟩, True.intro⟩, True.intro⟩, step122416⟩, True.intro⟩, True.intro⟩, step122417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122418 : Forces 14 118 13 [1,6,0,10,0,9,4,0,8,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step122419 : Forces 14 118 13 [1,6,12,10,0,9,4,0,8,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a508420294a)] ?_
  decide +kernel

theorem step179462 : Forces 14 118 16 [1,6,0,10,12,9,4,0,8,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step179463 : Forces 14 118 16 [1,6,15,10,12,9,4,0,8,0,11,3,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step186109 : Forces 14 118 18 [1,6,0,10,12,9,4,15,8,0,11,3,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186110 : Forces 14 118 18 [1,6,17,10,12,9,4,15,8,0,11,3,2] [] Required := by
  refine collision 1 3 7 9 23 ?_
  decide +kernel

theorem step186111 : Forces 14 118 18 [1,6,0,10,12,9,4,15,8,17,11,3,2] [] Required := by
  refine collision 3 6 9 12 31 ?_
  decide +kernel

theorem step184201 : Forces 14 118 17 [1,6,0,10,12,9,4,15,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step186109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186110⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186111⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179464 : Forces 14 118 16 [1,6,0,10,12,9,4,15,8,0,11,3,2] [] Required := by
  refine advance 10 13 ?_ step184201
  decide +kernel

theorem step179465 : Forces 14 118 16 [1,6,0,10,12,9,4,0,8,15,11,3,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step171095 : Forces 14 118 15 [1,6,0,10,12,9,4,0,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step179462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179463⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179464⟩, True.intro⟩, step179465⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155413 : Forces 14 118 14 [1,6,0,10,12,9,4,0,8,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step171095
  decide +kernel

theorem step122420 : Forces 14 118 13 [1,6,0,10,12,9,4,0,8,0,11,3,2] [] Required := by
  refine advance 5 7 ?_ step155413
  decide +kernel

theorem step122421 : Forces 14 118 13 [1,6,0,10,0,9,4,12,8,0,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step122422 : Forces 14 118 13 [1,6,0,10,0,9,4,0,8,12,11,3,2] [] Required := by
  refine priced 10002 [(476,p 0x2a520e250622394824418820c2),(476,p 0x2a4a0e21061e394824418820c2),(238,p 0x26420e21061e394824418820c2),(477,p 0x26420e21061e314824418820c2)] ?_
  decide +kernel

theorem step74915 : Forces 14 118 12 [1,6,0,10,0,9,4,0,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step122418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122419⟩, True.intro⟩, step122420⟩, True.intro⟩, True.intro⟩, step122421⟩, True.intro⟩, step122422⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39242 : Forces 14 118 11 [1,6,0,10,0,9,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step74910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74911⟩, True.intro⟩, step74912⟩, True.intro⟩, True.intro⟩, step74913⟩, True.intro⟩, step74914⟩, step74915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74916 : Forces 14 118 12 [1,6,0,0,10,9,4,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step122423 : Forces 14 118 13 [1,6,11,0,10,9,4,0,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step122424 : Forces 14 118 13 [1,6,11,12,10,9,4,0,8,0,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step122425 : Forces 14 118 13 [1,6,11,0,10,9,4,12,8,0,0,3,2] [] Required := by
  refine priced 9999 [(606,p 0xdb66a92294814a38a51878e41862083102),(1515,p 0x1b54a5242108)] ?_
  decide +kernel

theorem step171096 : Forces 14 118 15 [1,6,11,0,10,9,4,0,8,12,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step171097 : Forces 14 118 15 [1,6,11,14,10,9,4,0,8,12,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step171098 : Forces 14 118 15 [1,6,11,0,10,9,4,14,8,12,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step171099 : Forces 14 118 15 [1,6,11,0,10,9,4,0,8,12,14,3,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step155414 : Forces 14 118 14 [1,6,11,0,10,9,4,0,8,12,0,3,2] [] Required := by
  refine splitGap ?_ step171096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171097⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171098⟩, True.intro⟩, True.intro⟩, step171099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122426 : Forces 14 118 13 [1,6,11,0,10,9,4,0,8,12,0,3,2] [] Required := by
  refine advance 5 7 ?_ step155414
  decide +kernel

theorem step122427 : Forces 14 118 13 [1,6,11,0,10,9,4,0,8,0,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step74917 : Forces 14 118 12 [1,6,11,0,10,9,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step122423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122424⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122425⟩, True.intro⟩, step122426⟩, step122427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122428 : Forces 14 118 13 [1,6,0,11,10,9,4,0,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step122429 : Forces 14 118 13 [1,6,12,11,10,9,4,0,8,0,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step122430 : Forces 14 118 13 [1,6,0,11,10,9,4,12,8,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step122431 : Forces 14 118 13 [1,6,0,11,10,9,4,0,8,12,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a4a948389418420a34518828c2),(370,p 0xd9ab50d5a4a948389418420a2c418820c2)] ?_
  decide +kernel

theorem step171100 : Forces 14 118 15 [1,6,0,11,10,9,4,0,8,0,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step171101 : Forces 14 118 15 [1,6,14,11,10,9,4,0,8,0,12,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step184202 : Forces 14 118 17 [1,6,0,11,10,9,4,14,8,0,12,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184203 : Forces 14 118 17 [1,6,16,11,10,9,4,14,8,0,12,3,2] [] Required := by
  refine collision 1 3 7 9 22 ?_
  decide +kernel

theorem step184204 : Forces 14 118 17 [1,6,0,11,10,9,4,14,8,16,12,3,2] [] Required := by
  refine priced 58 [(4,p 0x34518828c2),(2,p 0x24418820c2),(2,p 0x1c318818c2)] ?_
  decide +kernel

theorem step179466 : Forces 14 118 16 [1,6,0,11,10,9,4,14,8,0,12,3,2] [] Required := by
  refine splitGap ?_ step184202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184203⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184204⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171102 : Forces 14 118 15 [1,6,0,11,10,9,4,14,8,0,12,3,2] [] Required := by
  refine advance 10 12 ?_ step179466
  decide +kernel

theorem step171103 : Forces 14 118 15 [1,6,0,11,10,9,4,0,8,14,12,3,2] [] Required := by
  refine collision 3 7 8 11 34 ?_
  decide +kernel

theorem step155415 : Forces 14 118 14 [1,6,0,11,10,9,4,0,8,0,12,3,2] [] Required := by
  refine splitGap ?_ step171100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171101⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171102⟩, True.intro⟩, step171103⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122432 : Forces 14 118 13 [1,6,0,11,10,9,4,0,8,0,12,3,2] [] Required := by
  refine advance 5 7 ?_ step155415
  decide +kernel

theorem step74918 : Forces 14 118 12 [1,6,0,11,10,9,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step122428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122429⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122430⟩, True.intro⟩, step122431⟩, step122432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74919 : Forces 14 118 12 [1,6,0,0,10,9,4,11,8,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step74920 : Forces 14 118 12 [1,6,0,0,10,9,4,0,8,11,0,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step122433 : Forces 14 118 13 [1,6,0,0,10,9,4,0,8,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step122434 : Forces 14 118 13 [1,6,12,0,10,9,4,0,8,0,11,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step179467 : Forces 14 118 16 [1,6,0,12,10,9,4,0,8,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step179468 : Forces 14 118 16 [1,6,15,12,10,9,4,0,8,0,11,3,2] [] Required := by
  refine collision 0 3 3 5 22 ?_
  decide +kernel

theorem step179469 : Forces 14 118 16 [1,6,0,12,10,9,4,15,8,0,11,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step179470 : Forces 14 118 16 [1,6,0,12,10,9,4,0,8,15,11,3,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step171104 : Forces 14 118 15 [1,6,0,12,10,9,4,0,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step179467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179468⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179469⟩, True.intro⟩, step179470⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155416 : Forces 14 118 14 [1,6,0,12,10,9,4,0,8,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step171104
  decide +kernel

theorem step122435 : Forces 14 118 13 [1,6,0,12,10,9,4,0,8,0,11,3,2] [] Required := by
  refine advance 5 7 ?_ step155416
  decide +kernel

theorem step122436 : Forces 14 118 13 [1,6,0,0,10,9,4,12,8,0,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step122437 : Forces 14 118 13 [1,6,0,0,10,9,4,0,8,12,11,3,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step74921 : Forces 14 118 12 [1,6,0,0,10,9,4,0,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step122433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122434⟩, step122435⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122436⟩, True.intro⟩, step122437⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39243 : Forces 14 118 11 [1,6,0,0,10,9,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step74916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74917⟩, step74918⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74919⟩, True.intro⟩, step74920⟩, step74921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39244 : Forces 14 118 11 [1,6,0,0,0,9,4,10,8,0,0,3,2] [] Required := by
  refine priced 9999 [(278,p 0x36d9aa48a520528e44f24418820c2),(555,p 0x36d94a48a520528e44d24418820c2),(278,p 0x1b6ca52452903cd24418820c2),(833,p 0xdaa52923cb24318818c2)] ?_
  decide +kernel

theorem step74922 : Forces 14 118 12 [1,6,0,0,0,9,4,0,8,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step74923 : Forces 14 118 12 [1,6,11,0,0,9,4,0,8,10,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step74924 : Forces 14 118 12 [1,6,0,11,0,9,4,0,8,10,0,3,2] [] Required := by
  refine priced 10001 [(556,p 0x366ad435692a520e290622394834518828c2),(555,p 0x366ad435692a520e25061e39482c418820c2)] ?_
  decide +kernel

theorem step122438 : Forces 14 118 13 [1,6,0,0,11,9,4,0,8,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step122439 : Forces 14 118 13 [1,6,12,0,11,9,4,0,8,10,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step122440 : Forces 14 118 13 [1,6,0,12,11,9,4,0,8,10,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a4a948389418420a34518828c2),(370,p 0xd9ab50d5a4a948389418420a2c418820c2)] ?_
  decide +kernel

theorem step122441 : Forces 14 118 13 [1,6,0,0,11,9,4,12,8,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step122442 : Forces 14 118 13 [1,6,0,0,11,9,4,0,8,10,12,3,2] [] Required := by
  refine priced 40 [(3,p 0x2a520e250610828f2c418820c2),(1,p 0x13250710830f2c418820c2),(4,p 0x890838b1c318818c2)] ?_
  decide +kernel

theorem step74925 : Forces 14 118 12 [1,6,0,0,11,9,4,0,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step122438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122439⟩, step122440⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122441⟩, True.intro⟩, True.intro⟩, step122442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74926 : Forces 14 118 12 [1,6,0,0,0,9,4,11,8,10,0,3,2] [] Required := by
  refine priced 10001 [(263,p 0x6cd5a85ad244f2c418820c2),(526,p 0x6cd5a85ad244f24418820c2),(264,p 0x366ad444f24418820c2),(263,p 0x366ad43cd24418820c2),(263,p 0x3662d43cb24318818c2)] ?_
  decide +kernel

theorem step74927 : Forces 14 118 12 [1,6,0,0,0,9,4,0,8,10,11,3,2] [] Required := by
  refine priced 25 [(2,p 0x54941c4a0c44f34418820c2),(1,p 0x4c941c4a0c3cd24418820c2),(1,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step39245 : Forces 14 118 11 [1,6,0,0,0,9,4,0,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step74922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74923⟩, step74924⟩, step74925⟩, True.intro⟩, True.intro⟩, step74926⟩, True.intro⟩, True.intro⟩, step74927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39246 : Forces 14 118 11 [1,6,0,0,0,9,4,0,8,0,10,3,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step21064 : Forces 14 118 10 [1,6,0,0,0,9,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step39240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39241⟩, step39242⟩, step39243⟩, True.intro⟩, True.intro⟩, step39244⟩, True.intro⟩, step39245⟩, step39246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39247 : Forces 14 118 11 [1,6,0,0,0,0,4,9,8,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a39344f34518828c2),(2,p 0x6db294914a4113cd24418820c2),(2,p 0xd94a50f3491c318818c2)] ?_
  decide +kernel

theorem step39248 : Forces 14 118 11 [1,6,10,0,0,0,4,9,8,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step74928 : Forces 14 118 12 [1,6,0,10,0,0,4,9,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step74929 : Forces 14 118 12 [1,6,11,10,0,0,4,9,8,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step74930 : Forces 14 118 12 [1,6,0,10,11,0,4,9,8,0,0,3,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step74931 : Forces 14 118 12 [1,6,0,10,0,11,4,9,8,0,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x1b6cc524529029472239482c418820c2),(1,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step74932 : Forces 14 118 12 [1,6,0,10,0,0,4,9,8,11,0,3,2] [] Required := by
  refine priced 5000 [(326,p 0xd9ab50d5a49a239482c518828c2),(109,p 0xd9ab50b5a49a239482c418820c2),(217,p 0x6cd5a889e294824418820c2)] ?_
  decide +kernel

theorem step74933 : Forces 14 118 12 [1,6,0,10,0,0,4,9,8,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x529434529418c6)] ?_
  decide +kernel

theorem step39249 : Forces 14 118 11 [1,6,0,10,0,0,4,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step74928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74929⟩, True.intro⟩, step74930⟩, step74931⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74932⟩, step74933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74934 : Forces 14 118 12 [1,6,0,0,10,0,4,9,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step74935 : Forces 14 118 12 [1,6,11,0,10,0,4,9,8,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step74936 : Forces 14 118 12 [1,6,0,11,10,0,4,9,8,0,0,3,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step74937 : Forces 14 118 12 [1,6,0,0,10,11,4,9,8,0,0,3,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step74938 : Forces 14 118 12 [1,6,0,0,10,0,4,9,8,11,0,3,2] [] Required := by
  refine priced 80 [(1,p 0x366ad435691ab40b59ca92628f2c518828c2),(3,p 0x1b356a1ab48b5a0a92628f2c518828c2),(1,p 0x1b356a1ab48b5a0990628f2c518828c2),(3,p 0xd9ab50d5a4990628f2c518828c2)] ?_
  decide +kernel

theorem step74939 : Forces 14 118 12 [1,6,0,0,10,0,4,9,8,0,11,3,2] [] Required := by
  refine priced 9999 [(476,p 0x1b35491aa40d51ca92629134518828c2),(1667,p 0x294a0e630b1c318818c2),(238,p 0x52941cc61218c6),(714,p 0x2108)] ?_
  decide +kernel

theorem step39250 : Forces 14 118 11 [1,6,0,0,10,0,4,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step74934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74935⟩, step74936⟩, True.intro⟩, step74937⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74938⟩, step74939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39251 : Forces 14 118 11 [1,6,0,0,0,10,4,9,8,0,0,3,2] [] Required := by
  refine priced 9999 [(278,p 0x36d9aa48a520528e44f24418820c2),(555,p 0x36d94a48a520528e44d24418820c2),(278,p 0x1b6ca52452903cd24418820c2),(833,p 0xdaa52923cb24318818c2)] ?_
  decide +kernel

theorem step39252 : Forces 14 118 11 [1,6,0,0,0,0,4,9,8,10,0,3,2] [] Required := by
  refine priced 10001 [(313,p 0x1b356a1ab4954cf2c518828c2),(312,p 0x1b356a1ab49344f2c518828c2),(625,p 0x1b356a16b4933cb2c418820c2)] ?_
  decide +kernel

theorem step39253 : Forces 14 118 11 [1,6,0,0,0,0,4,9,8,0,10,3,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step21065 : Forces 14 118 10 [1,6,0,0,0,0,4,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step39247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39248⟩, step39249⟩, step39250⟩, step39251⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39252⟩, step39253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39254 : Forces 14 118 11 [1,6,0,0,0,0,4,0,8,9,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b94839344f34518828c2),(2,p 0x6cd5a8a9283913cd24418820c2),(2,p 0xd5ac990838f3491c318818c2)] ?_
  decide +kernel

theorem step39255 : Forces 14 118 11 [1,6,10,0,0,0,4,0,8,9,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step39256 : Forces 14 118 11 [1,6,0,10,0,0,4,0,8,9,0,3,2] [] Required := by
  refine priced 34 [(1,p 0x6cd5a86ad254a41caa239482c518828c2),(2,p 0x6cd5a86ad254a41c99e39482c518828c2),(1,p 0x6cd5a85ad254a41c99e31482c418820c2)] ?_
  decide +kernel

theorem step74940 : Forces 14 118 12 [1,6,0,0,10,0,4,0,8,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step74941 : Forces 14 118 12 [1,6,11,0,10,0,4,0,8,9,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step74942 : Forces 14 118 12 [1,6,0,11,10,0,4,0,8,9,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step74943 : Forces 14 118 12 [1,6,0,0,10,11,4,0,8,9,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0x366ad435692a520e250610828f2c518828c2),(555,p 0x366ad435692a520e250610828f2c418820c2)] ?_
  decide +kernel

theorem step74944 : Forces 14 118 12 [1,6,0,0,10,0,4,11,8,9,0,3,2] [] Required := by
  refine priced 80 [(1,p 0x366ad435691ab40b59ca92628f2c518828c2),(3,p 0x1b356a1ab48b5a0a92628f2c518828c2),(1,p 0x1b356a1ab48b5a0990628f2c518828c2),(3,p 0xd9ab50d5a4990628f2c518828c2)] ?_
  decide +kernel

theorem step74945 : Forces 14 118 12 [1,6,0,0,10,0,4,0,8,9,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step39257 : Forces 14 118 11 [1,6,0,0,10,0,4,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step74940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74941⟩, step74942⟩, True.intro⟩, step74943⟩, True.intro⟩, step74944⟩, True.intro⟩, True.intro⟩, step74945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74946 : Forces 14 118 12 [1,6,0,0,0,10,4,0,8,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step74947 : Forces 14 118 12 [1,6,11,0,0,10,4,0,8,9,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step74948 : Forces 14 118 12 [1,6,0,11,0,10,4,0,8,9,0,3,2] [] Required := by
  refine priced 10001 [(556,p 0x366ad435692a520e290622394834518828c2),(555,p 0x366ad435692a520e25061e39482c418820c2)] ?_
  decide +kernel

theorem step74949 : Forces 14 118 12 [1,6,0,0,11,10,4,0,8,9,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0x366ad435692a520e250610828f2c518828c2),(555,p 0x366ad435692a520e250610828f2c418820c2)] ?_
  decide +kernel

theorem step74950 : Forces 14 118 12 [1,6,0,0,0,10,4,11,8,9,0,3,2] [] Required := by
  refine priced 10001 [(263,p 0x6cd5a85ad244f2c418820c2),(526,p 0x6cd5a85ad244f24418820c2),(264,p 0x366ad444f24418820c2),(263,p 0x366ad43cd24418820c2),(263,p 0x3662d43cb24318818c2)] ?_
  decide +kernel

theorem step74951 : Forces 14 118 12 [1,6,0,0,0,10,4,0,8,9,11,3,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step39258 : Forces 14 118 11 [1,6,0,0,0,10,4,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step74946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74947⟩, step74948⟩, step74949⟩, True.intro⟩, True.intro⟩, step74950⟩, True.intro⟩, True.intro⟩, step74951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39259 : Forces 14 118 11 [1,6,0,0,0,0,4,10,8,9,0,3,2] [] Required := by
  refine priced 10001 [(313,p 0x1b356a1ab4954cf2c518828c2),(312,p 0x1b356a1ab49344f2c518828c2),(625,p 0x1b356a16b4933cb2c418820c2)] ?_
  decide +kernel

theorem step39260 : Forces 14 118 11 [1,6,0,0,0,0,4,0,8,9,10,3,2] [] Required := by
  refine priced 58 [(4,p 0xb94839344f34518828c2),(2,p 0xa9283913cd24418820c2),(2,p 0x990838f3491c318818c2)] ?_
  decide +kernel

theorem step21066 : Forces 14 118 10 [1,6,0,0,0,0,4,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step39254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39255⟩, step39256⟩, step39257⟩, step39258⟩, True.intro⟩, step39259⟩, True.intro⟩, True.intro⟩, step39260⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
