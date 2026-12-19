import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step27076 : Forces 14 118 11 [1,3,0,5,0,0,9,0,7,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step27077 : Forces 14 118 11 [1,3,10,5,0,0,9,0,7,0,0,6,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e4cf1ca40a51852882942),(834,p 0xdaa52924c941c79a2948)] ?_
  decide +kernel

theorem step50020 : Forces 14 118 12 [1,3,0,5,10,0,9,0,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step50021 : Forces 14 118 12 [1,3,11,5,10,0,9,0,7,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step50022 : Forces 14 118 12 [1,3,0,5,10,11,9,0,7,0,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x36d9aa4972907128309414420834618830c2),(454,p 0x1b6cd524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step88390 : Forces 14 118 13 [1,3,0,5,10,0,9,11,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step88391 : Forces 14 118 13 [1,3,12,5,10,0,9,11,7,0,0,6,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step88392 : Forces 14 118 13 [1,3,0,5,10,12,9,11,7,0,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step88393 : Forces 14 118 13 [1,3,0,5,10,0,9,11,7,12,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step88394 : Forces 14 118 13 [1,3,0,5,10,0,9,11,7,0,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step50023 : Forces 14 118 12 [1,3,0,5,10,0,9,11,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step88390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88391⟩, True.intro⟩, True.intro⟩, step88392⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88393⟩, step88394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50024 : Forces 14 118 12 [1,3,0,5,10,0,9,0,7,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step88395 : Forces 14 118 13 [1,3,0,5,10,0,9,0,7,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step88396 : Forces 14 118 13 [1,3,12,5,10,0,9,0,7,0,11,6,2] [] Required := by
  refine collision 2 4 10 12 17 ?_
  decide +kernel

theorem step88397 : Forces 14 118 13 [1,3,0,5,10,12,9,0,7,0,11,6,2] [] Required := by
  refine priced 9 [(1,p 0x6cd524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step88398 : Forces 14 118 13 [1,3,0,5,10,0,9,12,7,0,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step88399 : Forces 14 118 13 [1,3,0,5,10,0,9,0,7,12,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step50025 : Forces 14 118 12 [1,3,0,5,10,0,9,0,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step88395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88396⟩, True.intro⟩, True.intro⟩, step88397⟩, True.intro⟩, step88398⟩, True.intro⟩, step88399⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27078 : Forces 14 118 11 [1,3,0,5,10,0,9,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step50020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50021⟩, True.intro⟩, True.intro⟩, step50022⟩, True.intro⟩, step50023⟩, True.intro⟩, step50024⟩, step50025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50026 : Forces 14 118 12 [1,3,0,5,0,10,9,0,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step50027 : Forces 14 118 12 [1,3,11,5,0,10,9,0,7,0,0,6,2] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step50028 : Forces 14 118 12 [1,3,0,5,11,10,9,0,7,0,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x36d9aa4972907128309414420834618830c2),(454,p 0x1b6cd524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step88400 : Forces 14 118 13 [1,3,0,5,0,10,9,11,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step88401 : Forces 14 118 13 [1,3,12,5,0,10,9,11,7,0,0,6,2] [] Required := by
  refine collision 1 4 6 8 20 ?_
  decide +kernel

theorem step88402 : Forces 14 118 13 [1,3,0,5,12,10,9,11,7,0,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step88403 : Forces 14 118 13 [1,3,0,5,0,10,9,11,7,12,0,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step88404 : Forces 14 118 13 [1,3,0,5,0,10,9,11,7,0,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step50029 : Forces 14 118 12 [1,3,0,5,0,10,9,11,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step88400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88401⟩, True.intro⟩, step88402⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88403⟩, step88404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50030 : Forces 14 118 12 [1,3,0,5,0,10,9,0,7,11,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e25061e39482c518828c2)] ?_
  decide +kernel

theorem step50031 : Forces 14 118 12 [1,3,0,5,0,10,9,0,7,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step27079 : Forces 14 118 11 [1,3,0,5,0,10,9,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step50026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50027⟩, True.intro⟩, step50028⟩, True.intro⟩, True.intro⟩, step50029⟩, True.intro⟩, step50030⟩, step50031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50032 : Forces 14 118 12 [1,3,0,5,0,0,9,10,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step50033 : Forces 14 118 12 [1,3,11,5,0,0,9,10,7,0,0,6,2] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step88405 : Forces 14 118 13 [1,3,0,5,11,0,9,10,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step88406 : Forces 14 118 13 [1,3,12,5,11,0,9,10,7,0,0,6,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step88407 : Forces 14 118 13 [1,3,0,5,11,12,9,10,7,0,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x36d9aa48b520528e34618830c2),(454,p 0x36d9aa48b520528e34518828c2)] ?_
  decide +kernel

theorem step88408 : Forces 14 118 13 [1,3,0,5,11,0,9,10,7,12,0,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step133687 : Forces 14 118 14 [1,3,0,5,11,0,9,10,7,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step133688 : Forces 14 118 14 [1,3,13,5,11,0,9,10,7,0,12,6,2] [] Required := by
  refine collision 2 4 10 12 18 ?_
  decide +kernel

theorem step160890 : Forces 14 118 15 [1,3,0,5,11,13,9,10,7,0,12,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step160891 : Forces 14 118 15 [1,3,14,5,11,13,9,10,7,0,12,6,2] [] Required := by
  refine collision 0 3 10 12 18 ?_
  decide +kernel

theorem step160892 : Forces 14 118 15 [1,3,0,5,11,13,9,10,7,14,12,6,2] [] Required := by
  refine collision 5 8 9 12 32 ?_
  decide +kernel

theorem step133689 : Forces 14 118 14 [1,3,0,5,11,13,9,10,7,0,12,6,2] [] Required := by
  refine splitGap ?_ step160890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160891⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160892⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133690 : Forces 14 118 14 [1,3,0,5,11,0,9,10,7,13,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step88409 : Forces 14 118 13 [1,3,0,5,11,0,9,10,7,0,12,6,2] [] Required := by
  refine splitGap ?_ step133687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133688⟩, True.intro⟩, True.intro⟩, step133689⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133690⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50034 : Forces 14 118 12 [1,3,0,5,11,0,9,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step88405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88406⟩, True.intro⟩, True.intro⟩, step88407⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88408⟩, step88409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88410 : Forces 14 118 13 [1,3,0,5,0,11,9,10,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step88411 : Forces 14 118 13 [1,3,12,5,0,11,9,10,7,0,0,6,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step88412 : Forces 14 118 13 [1,3,0,5,12,11,9,10,7,0,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step88413 : Forces 14 118 13 [1,3,0,5,0,11,9,10,7,12,0,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step88414 : Forces 14 118 13 [1,3,0,5,0,11,9,10,7,0,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step50035 : Forces 14 118 12 [1,3,0,5,0,11,9,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step88410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88411⟩, True.intro⟩, step88412⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88413⟩, step88414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50036 : Forces 14 118 12 [1,3,0,5,0,0,9,10,7,11,0,6,2] [] Required := by
  refine priced 51 [(4,p 0x1b356a1ab48b5a09a239482c518828c2),(1,p 0xd9ab50b5a499e31482c518828c2),(1,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step50037 : Forces 14 118 12 [1,3,0,5,0,0,9,10,7,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step27080 : Forces 14 118 11 [1,3,0,5,0,0,9,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step50032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50033⟩, True.intro⟩, step50034⟩, step50035⟩, True.intro⟩, True.intro⟩, True.intro⟩, step50036⟩, step50037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27081 : Forces 14 118 11 [1,3,0,5,0,0,9,0,7,10,0,6,2] [] Required := by
  refine priced 10000 [(556,p 0x6cd5a86ad25ca41c99e39482c518828c2),(555,p 0x6cd5a862d254a41c99e39482c518828c2),(556,p 0x8420318c)] ?_
  decide +kernel

theorem step50038 : Forces 14 118 12 [1,3,0,5,0,0,9,0,7,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step50039 : Forces 14 118 12 [1,3,11,5,0,0,9,0,7,0,10,6,2] [] Required := by
  refine collision 2 4 10 12 16 ?_
  decide +kernel

theorem step50040 : Forces 14 118 12 [1,3,0,5,11,0,9,0,7,0,10,6,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step88415 : Forces 14 118 13 [1,3,0,5,0,11,9,0,7,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step88416 : Forces 14 118 13 [1,3,12,5,0,11,9,0,7,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step133691 : Forces 14 118 14 [1,3,0,5,12,11,9,0,7,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step133692 : Forces 14 118 14 [1,3,13,5,12,11,9,0,7,0,10,6,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step133693 : Forces 14 118 14 [1,3,0,5,12,11,9,13,7,0,10,6,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step133694 : Forces 14 118 14 [1,3,0,5,12,11,9,0,7,13,10,6,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step88417 : Forces 14 118 13 [1,3,0,5,12,11,9,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step133691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133693⟩, True.intro⟩, step133694⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133695 : Forces 14 118 14 [1,3,0,5,0,11,9,12,7,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step133696 : Forces 14 118 14 [1,3,13,5,0,11,9,12,7,0,10,6,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step133697 : Forces 14 118 14 [1,3,0,5,13,11,9,12,7,0,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step133698 : Forces 14 118 14 [1,3,0,5,0,11,9,12,7,13,10,6,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step88418 : Forces 14 118 13 [1,3,0,5,0,11,9,12,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step133695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133696⟩, True.intro⟩, step133697⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88419 : Forces 14 118 13 [1,3,0,5,0,11,9,0,7,12,10,6,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step50041 : Forces 14 118 12 [1,3,0,5,0,11,9,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step88415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88416⟩, True.intro⟩, step88417⟩, True.intro⟩, True.intro⟩, step88418⟩, True.intro⟩, step88419⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50042 : Forces 14 118 12 [1,3,0,5,0,0,9,11,7,0,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step50043 : Forces 14 118 12 [1,3,0,5,0,0,9,0,7,11,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step27082 : Forces 14 118 11 [1,3,0,5,0,0,9,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step50038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50039⟩, True.intro⟩, step50040⟩, step50041⟩, True.intro⟩, step50042⟩, True.intro⟩, step50043⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14102 : Forces 14 118 10 [1,3,0,5,0,0,9,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step27076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27077⟩, True.intro⟩, step27078⟩, step27079⟩, True.intro⟩, step27080⟩, True.intro⟩, step27081⟩, step27082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27083 : Forces 14 118 11 [1,3,0,5,0,0,0,9,7,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step27084 : Forces 14 118 11 [1,3,10,5,0,0,0,9,7,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xdaa529229482689a2948),(2,p 0xdaa529229482269a2948)] ?_
  decide +kernel

theorem step50044 : Forces 14 118 12 [1,3,0,5,10,0,0,9,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step50045 : Forces 14 118 12 [1,3,11,5,10,0,0,9,7,0,0,6,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step50046 : Forces 14 118 12 [1,3,0,5,10,11,0,9,7,0,0,6,2] [] Required := by
  refine priced 9997 [(417,p 0x36d9aa48d520a92730939441c834618830c2),(416,p 0x36d9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step88420 : Forces 14 118 13 [1,3,0,5,10,0,11,9,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step88421 : Forces 14 118 13 [1,3,12,5,10,0,11,9,7,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step88422 : Forces 14 118 13 [1,3,0,5,10,12,11,9,7,0,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step88423 : Forces 14 118 13 [1,3,0,5,10,0,11,9,7,12,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step88424 : Forces 14 118 13 [1,3,0,5,10,0,11,9,7,0,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step50047 : Forces 14 118 12 [1,3,0,5,10,0,11,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step88420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88421⟩, True.intro⟩, True.intro⟩, step88422⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88423⟩, step88424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50048 : Forces 14 118 12 [1,3,0,5,10,0,0,9,7,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step88425 : Forces 14 118 13 [1,3,0,5,10,0,0,9,7,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step88426 : Forces 14 118 13 [1,3,12,5,10,0,0,9,7,0,11,6,2] [] Required := by
  refine collision 2 4 10 12 17 ?_
  decide +kernel

theorem step88427 : Forces 14 118 13 [1,3,0,5,10,12,0,9,7,0,11,6,2] [] Required := by
  refine priced 12 [(1,p 0xd9aa48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step133699 : Forces 14 118 14 [1,3,0,5,10,0,12,9,7,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step133700 : Forces 14 118 14 [1,3,13,5,10,0,12,9,7,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step133701 : Forces 14 118 14 [1,3,0,5,10,13,12,9,7,0,11,6,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step133702 : Forces 14 118 14 [1,3,0,5,10,0,12,9,7,13,11,6,2] [] Required := by
  refine priced 10000 [(513,p 0x4c831441882c518828c2),(256,p 0x44831431882c418820c2),(513,p 0x44731431882c418820c2)] ?_
  decide +kernel

theorem step88428 : Forces 14 118 13 [1,3,0,5,10,0,12,9,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step133699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133700⟩, True.intro⟩, True.intro⟩, step133701⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133702⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88429 : Forces 14 118 13 [1,3,0,5,10,0,0,9,7,12,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step50049 : Forces 14 118 12 [1,3,0,5,10,0,0,9,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step88425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88426⟩, True.intro⟩, True.intro⟩, step88427⟩, step88428⟩, True.intro⟩, True.intro⟩, step88429⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27085 : Forces 14 118 11 [1,3,0,5,10,0,0,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step50044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50045⟩, True.intro⟩, True.intro⟩, step50046⟩, step50047⟩, True.intro⟩, True.intro⟩, step50048⟩, step50049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50050 : Forces 14 118 12 [1,3,0,5,0,10,0,9,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step50051 : Forces 14 118 12 [1,3,11,5,0,10,0,9,7,0,0,6,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step50052 : Forces 14 118 12 [1,3,0,5,11,10,0,9,7,0,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step88430 : Forces 14 118 13 [1,3,0,5,0,10,11,9,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step88431 : Forces 14 118 13 [1,3,12,5,0,10,11,9,7,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step88432 : Forces 14 118 13 [1,3,0,5,12,10,11,9,7,0,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step133703 : Forces 14 118 14 [1,3,0,5,0,10,11,9,7,12,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step133704 : Forces 14 118 14 [1,3,13,5,0,10,11,9,7,12,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step133705 : Forces 14 118 14 [1,3,0,5,13,10,11,9,7,12,0,6,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step133706 : Forces 14 118 14 [1,3,0,5,0,10,11,9,7,12,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step88433 : Forces 14 118 13 [1,3,0,5,0,10,11,9,7,12,0,6,2] [] Required := by
  refine splitGap ?_ step133703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133704⟩, True.intro⟩, step133705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88434 : Forces 14 118 13 [1,3,0,5,0,10,11,9,7,0,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step50053 : Forces 14 118 12 [1,3,0,5,0,10,11,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step88430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88431⟩, True.intro⟩, step88432⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88433⟩, step88434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88435 : Forces 14 118 13 [1,3,0,5,0,10,0,9,7,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step88436 : Forces 14 118 13 [1,3,12,5,0,10,0,9,7,11,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step88437 : Forces 14 118 13 [1,3,0,5,12,10,0,9,7,11,0,6,2] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step133707 : Forces 14 118 14 [1,3,0,5,0,10,12,9,7,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step133708 : Forces 14 118 14 [1,3,13,5,0,10,12,9,7,11,0,6,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step133709 : Forces 14 118 14 [1,3,0,5,13,10,12,9,7,11,0,6,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step133710 : Forces 14 118 14 [1,3,0,5,0,10,12,9,7,11,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step88438 : Forces 14 118 13 [1,3,0,5,0,10,12,9,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step133707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133708⟩, True.intro⟩, step133709⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88439 : Forces 14 118 13 [1,3,0,5,0,10,0,9,7,11,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step50054 : Forces 14 118 12 [1,3,0,5,0,10,0,9,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step88435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88436⟩, True.intro⟩, step88437⟩, True.intro⟩, step88438⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88440 : Forces 14 118 13 [1,3,0,5,0,10,0,9,7,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step88441 : Forces 14 118 13 [1,3,12,5,0,10,0,9,7,0,11,6,2] [] Required := by
  refine collision 2 4 10 12 17 ?_
  decide +kernel

theorem step88442 : Forces 14 118 13 [1,3,0,5,12,10,0,9,7,0,11,6,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step133711 : Forces 14 118 14 [1,3,0,5,0,10,12,9,7,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step133712 : Forces 14 118 14 [1,3,13,5,0,10,12,9,7,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step133713 : Forces 14 118 14 [1,3,0,5,13,10,12,9,7,0,11,6,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step133714 : Forces 14 118 14 [1,3,0,5,0,10,12,9,7,13,11,6,2] [] Required := by
  refine collision 5 8 8 11 31 ?_
  decide +kernel

theorem step88443 : Forces 14 118 13 [1,3,0,5,0,10,12,9,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step133711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133712⟩, True.intro⟩, step133713⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133714⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88444 : Forces 14 118 13 [1,3,0,5,0,10,0,9,7,12,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step50055 : Forces 14 118 12 [1,3,0,5,0,10,0,9,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step88440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88441⟩, True.intro⟩, step88442⟩, True.intro⟩, step88443⟩, True.intro⟩, True.intro⟩, step88444⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27086 : Forces 14 118 11 [1,3,0,5,0,10,0,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step50050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50051⟩, True.intro⟩, step50052⟩, True.intro⟩, step50053⟩, True.intro⟩, True.intro⟩, step50054⟩, step50055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50056 : Forces 14 118 12 [1,3,0,5,0,0,10,9,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step50057 : Forces 14 118 12 [1,3,11,5,0,0,10,9,7,0,0,6,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step50058 : Forces 14 118 12 [1,3,0,5,11,0,10,9,7,0,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step88445 : Forces 14 118 13 [1,3,0,5,0,11,10,9,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step88446 : Forces 14 118 13 [1,3,12,5,0,11,10,9,7,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step88447 : Forces 14 118 13 [1,3,0,5,12,11,10,9,7,0,0,6,2] [] Required := by
  refine priced 9997 [(278,p 0x6db35491aa40a51c528c34618830c2),(555,p 0x36d9aa48b520528e34618830c2)] ?_
  decide +kernel

theorem step88448 : Forces 14 118 13 [1,3,0,5,0,11,10,9,7,12,0,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step133715 : Forces 14 118 14 [1,3,0,5,0,11,10,9,7,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step133716 : Forces 14 118 14 [1,3,13,5,0,11,10,9,7,0,12,6,2] [] Required := by
  refine collision 2 4 10 12 18 ?_
  decide +kernel

theorem step133717 : Forces 14 118 14 [1,3,0,5,13,11,10,9,7,0,12,6,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step133718 : Forces 14 118 14 [1,3,0,5,0,11,10,9,7,13,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step88449 : Forces 14 118 13 [1,3,0,5,0,11,10,9,7,0,12,6,2] [] Required := by
  refine splitGap ?_ step133715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133716⟩, True.intro⟩, step133717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133718⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50059 : Forces 14 118 12 [1,3,0,5,0,11,10,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step88445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88446⟩, True.intro⟩, step88447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88448⟩, step88449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50060 : Forces 14 118 12 [1,3,0,5,0,0,10,9,7,11,0,6,2] [] Required := by
  refine priced 51 [(4,p 0x1b356a1ab48b5a09a239482c518828c2),(1,p 0xd9ab50b5a499e31482c518828c2),(1,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step50061 : Forces 14 118 12 [1,3,0,5,0,0,10,9,7,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step27087 : Forces 14 118 11 [1,3,0,5,0,0,10,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step50056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50057⟩, True.intro⟩, step50058⟩, step50059⟩, True.intro⟩, True.intro⟩, True.intro⟩, step50060⟩, step50061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27088 : Forces 14 118 11 [1,3,0,5,0,0,0,9,7,10,0,6,2] [] Required := by
  refine priced 9997 [(357,p 0x6cd5a86ad22d682a9a2394834518828c2),(357,p 0x6cd5a86ad22d682a99e39482c518828c2),(357,p 0x366ad431692a99e31482c518828c2),(358,p 0x1e318c)] ?_
  decide +kernel

theorem step27089 : Forces 14 118 11 [1,3,0,5,0,0,0,9,7,0,10,6,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step14103 : Forces 14 118 10 [1,3,0,5,0,0,0,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step27083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27084⟩, True.intro⟩, step27085⟩, step27086⟩, step27087⟩, True.intro⟩, True.intro⟩, step27088⟩, step27089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14104 : Forces 14 118 10 [1,3,0,5,0,0,0,0,7,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4baaa9e394834518828c2)] ?_
  decide +kernel

theorem step27090 : Forces 14 118 11 [1,3,0,5,0,0,0,0,7,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa9a2394834518828c2),(2,p 0x6ca524aa689e314824418820c2),(2,p 0x294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step27091 : Forces 14 118 11 [1,3,10,5,0,0,0,0,7,0,9,6,2] [] Required := by
  refine collision 2 4 10 12 15 ?_
  decide +kernel

theorem step27092 : Forces 14 118 11 [1,3,0,5,10,0,0,0,7,0,9,6,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step50062 : Forces 14 118 12 [1,3,0,5,0,10,0,0,7,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step50063 : Forces 14 118 12 [1,3,11,5,0,10,0,0,7,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step88450 : Forces 14 118 13 [1,3,0,5,11,10,0,0,7,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step88451 : Forces 14 118 13 [1,3,12,5,11,10,0,0,7,0,9,6,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step88452 : Forces 14 118 13 [1,3,0,5,11,10,12,0,7,0,9,6,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c2c518828c2),(2,p 0x4210)] ?_
  decide +kernel

theorem step133719 : Forces 14 118 14 [1,3,0,5,11,10,0,12,7,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step133720 : Forces 14 118 14 [1,3,13,5,11,10,0,12,7,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step160893 : Forces 14 118 15 [1,3,0,5,11,10,13,12,7,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step160894 : Forces 14 118 15 [1,3,14,5,11,10,13,12,7,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step160895 : Forces 14 118 15 [1,3,0,5,11,10,13,12,7,14,9,6,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step133721 : Forces 14 118 14 [1,3,0,5,11,10,13,12,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step160893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160894⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160895⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133722 : Forces 14 118 14 [1,3,0,5,11,10,0,12,7,13,9,6,2] [] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step88453 : Forces 14 118 13 [1,3,0,5,11,10,0,12,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step133719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133720⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133721⟩, True.intro⟩, True.intro⟩, step133722⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88454 : Forces 14 118 13 [1,3,0,5,11,10,0,0,7,12,9,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step50064 : Forces 14 118 12 [1,3,0,5,11,10,0,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step88450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88451⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88452⟩, step88453⟩, True.intro⟩, step88454⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88455 : Forces 14 118 13 [1,3,0,5,0,10,11,0,7,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step88456 : Forces 14 118 13 [1,3,12,5,0,10,11,0,7,0,9,6,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step88457 : Forces 14 118 13 [1,3,0,5,12,10,11,0,7,0,9,6,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step133723 : Forces 14 118 14 [1,3,0,5,0,10,11,12,7,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step133724 : Forces 14 118 14 [1,3,13,5,0,10,11,12,7,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step133725 : Forces 14 118 14 [1,3,0,5,13,10,11,12,7,0,9,6,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step133726 : Forces 14 118 14 [1,3,0,5,0,10,11,12,7,13,9,6,2] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step88458 : Forces 14 118 13 [1,3,0,5,0,10,11,12,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step133723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133724⟩, True.intro⟩, step133725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133726⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88459 : Forces 14 118 13 [1,3,0,5,0,10,11,0,7,12,9,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step50065 : Forces 14 118 12 [1,3,0,5,0,10,11,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step88455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88456⟩, True.intro⟩, step88457⟩, True.intro⟩, True.intro⟩, step88458⟩, True.intro⟩, step88459⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88460 : Forces 14 118 13 [1,3,0,5,0,10,0,11,7,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step88461 : Forces 14 118 13 [1,3,12,5,0,10,0,11,7,0,9,6,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step88462 : Forces 14 118 13 [1,3,0,5,12,10,0,11,7,0,9,6,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step133727 : Forces 14 118 14 [1,3,0,5,0,10,12,11,7,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step133728 : Forces 14 118 14 [1,3,13,5,0,10,12,11,7,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step133729 : Forces 14 118 14 [1,3,0,5,13,10,12,11,7,0,9,6,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step133730 : Forces 14 118 14 [1,3,0,5,0,10,12,11,7,13,9,6,2] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step88463 : Forces 14 118 13 [1,3,0,5,0,10,12,11,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step133727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133728⟩, True.intro⟩, step133729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133730⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88464 : Forces 14 118 13 [1,3,0,5,0,10,0,11,7,12,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step50066 : Forces 14 118 12 [1,3,0,5,0,10,0,11,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step88460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88461⟩, True.intro⟩, step88462⟩, True.intro⟩, step88463⟩, True.intro⟩, True.intro⟩, step88464⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50067 : Forces 14 118 12 [1,3,0,5,0,10,0,0,7,11,9,6,2] [] Required := by
  refine priced 16 [(1,p 0x5d524e622394834518828c2),(1,p 0x55320e61e314824418820c2)] ?_
  decide +kernel

theorem step27093 : Forces 14 118 11 [1,3,0,5,0,10,0,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step50062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50063⟩, True.intro⟩, step50064⟩, True.intro⟩, step50065⟩, step50066⟩, True.intro⟩, step50067⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50068 : Forces 14 118 12 [1,3,0,5,0,0,10,0,7,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step50069 : Forces 14 118 12 [1,3,11,5,0,0,10,0,7,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step88465 : Forces 14 118 13 [1,3,0,5,11,0,10,0,7,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step88466 : Forces 14 118 13 [1,3,12,5,11,0,10,0,7,0,9,6,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step88467 : Forces 14 118 13 [1,3,0,5,11,12,10,0,7,0,9,6,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c2c518828c2),(2,p 0x4210)] ?_
  decide +kernel

theorem step133731 : Forces 14 118 14 [1,3,0,5,11,0,10,12,7,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step133732 : Forces 14 118 14 [1,3,13,5,11,0,10,12,7,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step133733 : Forces 14 118 14 [1,3,0,5,11,13,10,12,7,0,9,6,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step133734 : Forces 14 118 14 [1,3,0,5,11,0,10,12,7,13,9,6,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step88468 : Forces 14 118 13 [1,3,0,5,11,0,10,12,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step133731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133732⟩, True.intro⟩, True.intro⟩, step133733⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133734⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88469 : Forces 14 118 13 [1,3,0,5,11,0,10,0,7,12,9,6,2] [] Required := by
  refine priced 10 [(1,p 0x2e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step50070 : Forces 14 118 12 [1,3,0,5,11,0,10,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step88465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88466⟩, True.intro⟩, True.intro⟩, step88467⟩, True.intro⟩, step88468⟩, True.intro⟩, step88469⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88470 : Forces 14 118 13 [1,3,0,5,0,11,10,0,7,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step88471 : Forces 14 118 13 [1,3,12,5,0,11,10,0,7,0,9,6,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step88472 : Forces 14 118 13 [1,3,0,5,12,11,10,0,7,0,9,6,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step133735 : Forces 14 118 14 [1,3,0,5,0,11,10,12,7,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step133736 : Forces 14 118 14 [1,3,13,5,0,11,10,12,7,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step133737 : Forces 14 118 14 [1,3,0,5,13,11,10,12,7,0,9,6,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step133738 : Forces 14 118 14 [1,3,0,5,0,11,10,12,7,13,9,6,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step88473 : Forces 14 118 13 [1,3,0,5,0,11,10,12,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step133735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133736⟩, True.intro⟩, step133737⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133738⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88474 : Forces 14 118 13 [1,3,0,5,0,11,10,0,7,12,9,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step50071 : Forces 14 118 12 [1,3,0,5,0,11,10,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step88470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88471⟩, True.intro⟩, step88472⟩, True.intro⟩, True.intro⟩, step88473⟩, True.intro⟩, step88474⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88475 : Forces 14 118 13 [1,3,0,5,0,0,10,11,7,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step88476 : Forces 14 118 13 [1,3,12,5,0,0,10,11,7,0,9,6,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step88477 : Forces 14 118 13 [1,3,0,5,12,0,10,11,7,0,9,6,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step133739 : Forces 14 118 14 [1,3,0,5,0,12,10,11,7,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step133740 : Forces 14 118 14 [1,3,13,5,0,12,10,11,7,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step133741 : Forces 14 118 14 [1,3,0,5,13,12,10,11,7,0,9,6,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step133742 : Forces 14 118 14 [1,3,0,5,0,12,10,11,7,13,9,6,2] [] Required := by
  refine collision 6 9 9 12 28 ?_
  decide +kernel

theorem step88478 : Forces 14 118 13 [1,3,0,5,0,12,10,11,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step133739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133740⟩, True.intro⟩, step133741⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133742⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88479 : Forces 14 118 13 [1,3,0,5,0,0,10,11,7,12,9,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step50072 : Forces 14 118 12 [1,3,0,5,0,0,10,11,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step88475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88476⟩, True.intro⟩, step88477⟩, step88478⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88479⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50073 : Forces 14 118 12 [1,3,0,5,0,0,10,0,7,11,9,6,2] [] Required := by
  refine priced 16 [(1,p 0x5ca41c9a2394834518828c2),(1,p 0x54941c89e314824418820c2)] ?_
  decide +kernel

theorem step27094 : Forces 14 118 11 [1,3,0,5,0,0,10,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step50068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50069⟩, True.intro⟩, step50070⟩, step50071⟩, True.intro⟩, step50072⟩, True.intro⟩, step50073⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27095 : Forces 14 118 11 [1,3,0,5,0,0,0,10,7,0,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step27096 : Forces 14 118 11 [1,3,0,5,0,0,0,0,7,10,9,6,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step14105 : Forces 14 118 10 [1,3,0,5,0,0,0,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step27090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27091⟩, True.intro⟩, step27092⟩, step27093⟩, step27094⟩, step27095⟩, True.intro⟩, step27096⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
