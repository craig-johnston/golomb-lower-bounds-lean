import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40012 : Forces 14 118 11 [1,7,0,9,6,0,0,4,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c8314398834518828c2),(2,p 0xdb6a949413447314318824418820c2),(2,p 0x6d54c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step40013 : Forces 14 118 11 [1,7,10,9,6,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a99062873103186),(2,p 0xdb6a9494134473143188),(2,p 0x6d54c94a089e318a)] ?_
  decide +kernel

theorem step40014 : Forces 14 118 11 [1,7,0,9,6,10,0,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(592,p 0x6db6cd4a0a92730839441c834618830c2),(132,p 0x6db5ca4a0992730839441c834518828c2),(197,p 0x6db54a4a0990730839439c82c418820c2),(197,p 0x36aa64a5044739818c6)] ?_
  decide +kernel

theorem step76619 : Forces 14 118 12 [1,7,0,9,6,0,10,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step76620 : Forces 14 118 12 [1,7,11,9,6,0,10,4,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step76621 : Forces 14 118 12 [1,7,0,9,6,11,10,4,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step76622 : Forces 14 118 12 [1,7,0,9,6,0,10,4,11,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step76623 : Forces 14 118 12 [1,7,0,9,6,0,10,4,0,11,0,3,2] [] Required := by
  refine priced 5000 [(345,p 0x366ad46cc4a0524e4c8314418834518828c2),(86,p 0x366ad454a4a04a4e44831439882c518828c2),(86,p 0x366ad454a4a04a4e44731431882c518828c2)] ?_
  decide +kernel

theorem step76624 : Forces 14 118 12 [1,7,0,9,6,0,10,4,0,0,11,3,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step40015 : Forces 14 118 11 [1,7,0,9,6,0,10,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step76619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76620⟩, True.intro⟩, True.intro⟩, step76621⟩, True.intro⟩, True.intro⟩, step76622⟩, step76623⟩, step76624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40016 : Forces 14 118 11 [1,7,0,9,6,0,0,4,10,0,0,3,2] [] Required := by
  refine priced 10003 [(291,p 0x6db35491aa4154c9314418834618830c2),(407,p 0x6db35491aa4154c9314418834518828c2),(116,p 0x6d9294914a41344731431882c518828c2),(349,p 0x1b294a22318c24318818c2)] ?_
  decide +kernel

theorem step40017 : Forces 14 118 11 [1,7,0,9,6,0,0,4,0,10,0,3,2] [] Required := by
  refine priced 34 [(2,p 0x6cd5a8d9894154c8314418834518828c2),(1,p 0x6cd5a8a94941344831431882c418820c2),(1,p 0x6cd5a8a94941344631431882c418820c2)] ?_
  decide +kernel

theorem step40018 : Forces 14 118 11 [1,7,0,9,6,0,0,4,0,0,10,3,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step21438 : Forces 14 118 10 [1,7,0,9,6,0,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step40012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40013⟩, True.intro⟩, True.intro⟩, step40014⟩, step40015⟩, True.intro⟩, step40016⟩, step40017⟩, step40018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40019 : Forces 14 118 11 [1,7,0,0,6,9,0,4,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step76625 : Forces 14 118 12 [1,7,10,0,6,9,0,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step76626 : Forces 14 118 12 [1,7,10,11,6,9,0,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step76627 : Forces 14 118 12 [1,7,10,0,6,9,11,4,0,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step76628 : Forces 14 118 12 [1,7,10,0,6,9,0,4,11,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step124534 : Forces 14 118 13 [1,7,10,0,6,9,0,4,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step124535 : Forces 14 118 13 [1,7,10,12,6,9,0,4,0,11,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step156577 : Forces 14 118 14 [1,7,10,0,6,9,12,4,0,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step156578 : Forces 14 118 14 [1,7,10,13,6,9,12,4,0,11,0,3,2] [] Required := by
  refine collision 0 4 4 8 31 ?_
  decide +kernel

theorem step156579 : Forces 14 118 14 [1,7,10,0,6,9,12,4,13,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step156580 : Forces 14 118 14 [1,7,10,0,6,9,12,4,0,11,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step124536 : Forces 14 118 13 [1,7,10,0,6,9,12,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step156577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156578⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156579⟩, True.intro⟩, step156580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124537 : Forces 14 118 13 [1,7,10,0,6,9,0,4,12,11,0,3,2] [] Required := by
  refine priced 9998 [(313,p 0x1b356a1ab48d5a0a94730939488c41862083102),(416,p 0x1b356a1ab48d5a0a94730939478c41852082902),(104,p 0x1b356a1ab48d5a0a92730839468c41852082902)] ?_
  decide +kernel

theorem step124538 : Forces 14 118 13 [1,7,10,0,6,9,0,4,0,11,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step76629 : Forces 14 118 12 [1,7,10,0,6,9,0,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step124534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124535⟩, True.intro⟩, True.intro⟩, step124536⟩, True.intro⟩, step124537⟩, True.intro⟩, step124538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76630 : Forces 14 118 12 [1,7,10,0,6,9,0,4,0,0,11,3,2] [] Required := by
  refine priced 2 [(1,p 0x2e992940839c2908)] ?_
  decide +kernel

theorem step40020 : Forces 14 118 11 [1,7,10,0,6,9,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step76625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76626⟩, True.intro⟩, True.intro⟩, step76627⟩, True.intro⟩, step76628⟩, step76629⟩, step76630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40021 : Forces 14 118 11 [1,7,0,10,6,9,0,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(592,p 0x6db6cd4a0a92730839441c834618830c2),(132,p 0x6db5ca4a0992730839441c834518828c2),(197,p 0x6db54a4a0990730839439c82c418820c2),(197,p 0x36aa64a5044739818c6)] ?_
  decide +kernel

theorem step40022 : Forces 14 118 11 [1,7,0,0,6,9,10,4,0,0,0,3,2] [] Required := by
  refine priced 10002 [(1111,p 0x36daa5250252712930d2c418820c2),(556,p 0x36daa5250252712930d24318818c2)] ?_
  decide +kernel

theorem step40023 : Forces 14 118 11 [1,7,0,0,6,9,0,4,10,0,0,3,2] [] Required := by
  refine priced 10006 [(102,p 0x6db35491aa41728e614729134618830c2),(507,p 0x6db35491aa41524e612729134618830c2),(102,p 0x6db35491aa41524e612728d34518828c2),(457,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step76631 : Forces 14 118 12 [1,7,0,0,6,9,0,4,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step124539 : Forces 14 118 13 [1,7,11,0,6,9,0,4,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step124540 : Forces 14 118 13 [1,7,11,12,6,9,0,4,0,10,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step156581 : Forces 14 118 14 [1,7,11,0,6,9,12,4,0,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step156582 : Forces 14 118 14 [1,7,11,13,6,9,12,4,0,10,0,3,2] [] Required := by
  refine collision 1 4 4 8 31 ?_
  decide +kernel

theorem step156583 : Forces 14 118 14 [1,7,11,0,6,9,12,4,13,10,0,3,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step156584 : Forces 14 118 14 [1,7,11,0,6,9,12,4,0,10,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step124541 : Forces 14 118 13 [1,7,11,0,6,9,12,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step156581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156582⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156583⟩, True.intro⟩, step156584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124542 : Forces 14 118 13 [1,7,11,0,6,9,0,4,12,10,0,3,2] [] Required := by
  refine priced 51 [(3,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0x1b356a1ab48d5a0a94730939468c41852082902),(1,p 0x1ab59120e6122106)] ?_
  decide +kernel

theorem step124543 : Forces 14 118 13 [1,7,11,0,6,9,0,4,0,10,12,3,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step76632 : Forces 14 118 12 [1,7,11,0,6,9,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step124539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124540⟩, True.intro⟩, True.intro⟩, step124541⟩, True.intro⟩, step124542⟩, True.intro⟩, step124543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76633 : Forces 14 118 12 [1,7,0,11,6,9,0,4,0,10,0,3,2] [] Required := by
  refine priced 9998 [(583,p 0x366ad46cd4a0a92730939441c834618830c2),(334,p 0x1b356a2a525044839841ca2c418820c2),(166,p 0x1b356a2a4a5044839841ca24318818c2)] ?_
  decide +kernel

theorem step76634 : Forces 14 118 12 [1,7,0,0,6,9,11,4,0,10,0,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step76635 : Forces 14 118 12 [1,7,0,0,6,9,0,4,11,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step124544 : Forces 14 118 13 [1,7,0,0,6,9,0,4,0,10,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step124545 : Forces 14 118 13 [1,7,12,0,6,9,0,4,0,10,11,3,2] [] Required := by
  refine priced 3 [(1,p 0xa9294111ce6162106)] ?_
  decide +kernel

theorem step124546 : Forces 14 118 13 [1,7,0,12,6,9,0,4,0,10,11,3,2] [] Required := by
  refine priced 9998 [(650,p 0x6cd4a0a92730839441c834618830c2),(82,p 0x2a525044839841ca2c418820c2),(325,p 0x2a4a5044839841ca24318818c2),(81,p 0x2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step124547 : Forces 14 118 13 [1,7,0,0,6,9,12,4,0,10,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step124548 : Forces 14 118 13 [1,7,0,0,6,9,0,4,12,10,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step76636 : Forces 14 118 12 [1,7,0,0,6,9,0,4,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step124544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124545⟩, step124546⟩, True.intro⟩, True.intro⟩, step124547⟩, True.intro⟩, step124548⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40024 : Forces 14 118 11 [1,7,0,0,6,9,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step76631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76632⟩, step76633⟩, True.intro⟩, True.intro⟩, step76634⟩, True.intro⟩, step76635⟩, True.intro⟩, step76636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40025 : Forces 14 118 11 [1,7,0,0,6,9,0,4,0,0,10,3,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step21439 : Forces 14 118 10 [1,7,0,0,6,9,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step40019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40020⟩, step40021⟩, True.intro⟩, True.intro⟩, step40022⟩, True.intro⟩, step40023⟩, step40024⟩, step40025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40026 : Forces 14 118 11 [1,7,0,0,6,0,9,4,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step76637 : Forces 14 118 12 [1,7,10,0,6,0,9,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step76638 : Forces 14 118 12 [1,7,10,11,6,0,9,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step76639 : Forces 14 118 12 [1,7,10,0,6,11,9,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step124549 : Forces 14 118 13 [1,7,10,0,6,0,9,4,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step124550 : Forces 14 118 13 [1,7,10,12,6,0,9,4,11,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step124551 : Forces 14 118 13 [1,7,10,0,6,12,9,4,11,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step171772 : Forces 14 118 15 [1,7,10,0,6,0,9,4,11,12,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step171773 : Forces 14 118 15 [1,7,10,14,6,0,9,4,11,12,0,3,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step171774 : Forces 14 118 15 [1,7,10,0,6,14,9,4,11,12,0,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step171775 : Forces 14 118 15 [1,7,10,0,6,0,9,4,11,12,14,3,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step156585 : Forces 14 118 14 [1,7,10,0,6,0,9,4,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step171772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171773⟩, True.intro⟩, step171774⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124552 : Forces 14 118 13 [1,7,10,0,6,0,9,4,11,12,0,3,2] [] Required := by
  refine advance 6 8 ?_ step156585
  decide +kernel

theorem step124553 : Forces 14 118 13 [1,7,10,0,6,0,9,4,11,0,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step76640 : Forces 14 118 12 [1,7,10,0,6,0,9,4,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step124549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124550⟩, True.intro⟩, step124551⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124552⟩, step124553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124554 : Forces 14 118 13 [1,7,10,0,6,0,9,4,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step124555 : Forces 14 118 13 [1,7,10,12,6,0,9,4,0,11,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step124556 : Forces 14 118 13 [1,7,10,0,6,12,9,4,0,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step171776 : Forces 14 118 15 [1,7,10,0,6,0,9,4,12,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step171777 : Forces 14 118 15 [1,7,10,14,6,0,9,4,12,11,0,3,2] [] Required := by
  refine priced 8 [(1,p 0xd9ab50b5a45ad04c83143188)] ?_
  decide +kernel

theorem step171778 : Forces 14 118 15 [1,7,10,0,6,14,9,4,12,11,0,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step171779 : Forces 14 118 15 [1,7,10,0,6,0,9,4,12,11,14,3,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step156586 : Forces 14 118 14 [1,7,10,0,6,0,9,4,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step171776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171777⟩, True.intro⟩, step171778⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124557 : Forces 14 118 13 [1,7,10,0,6,0,9,4,12,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step156586
  decide +kernel

theorem step124558 : Forces 14 118 13 [1,7,10,0,6,0,9,4,0,11,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step76641 : Forces 14 118 12 [1,7,10,0,6,0,9,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step124554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124555⟩, True.intro⟩, step124556⟩, True.intro⟩, True.intro⟩, step124557⟩, True.intro⟩, step124558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76642 : Forces 14 118 12 [1,7,10,0,6,0,9,4,0,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step40027 : Forces 14 118 11 [1,7,10,0,6,0,9,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step76637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76638⟩, True.intro⟩, step76639⟩, True.intro⟩, True.intro⟩, step76640⟩, step76641⟩, step76642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76643 : Forces 14 118 12 [1,7,0,10,6,0,9,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step76644 : Forces 14 118 12 [1,7,11,10,6,0,9,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(435,p 0x6db5ca4a0524e4c83143988),(869,p 0x36daa5250252722398a),(435,p 0x36baa4a50252722318a)] ?_
  decide +kernel

theorem step76645 : Forces 14 118 12 [1,7,0,10,6,11,9,4,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step76646 : Forces 14 118 12 [1,7,0,10,6,0,9,4,11,0,0,3,2] [] Required := by
  refine priced 33 [(2,p 0x36d9aa48d520528e4c9314418834518828c2),(1,p 0x1b6ca524529044831431882c518828c2),(1,p 0x1b294a1a318a24318818c2)] ?_
  decide +kernel

theorem step76647 : Forces 14 118 12 [1,7,0,10,6,0,9,4,0,11,0,3,2] [] Required := by
  refine priced 10003 [(556,p 0x366ad46cd4a0524e4c8314418834518828c2),(277,p 0x366ad454a4a04a4e44831431882c518828c2),(278,p 0x366ad454a4a04a4e44831431882c418820c2)] ?_
  decide +kernel

theorem step76648 : Forces 14 118 12 [1,7,0,10,6,0,9,4,0,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step40028 : Forces 14 118 11 [1,7,0,10,6,0,9,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step76643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76644⟩, True.intro⟩, True.intro⟩, step76645⟩, True.intro⟩, True.intro⟩, step76646⟩, step76647⟩, step76648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40029 : Forces 14 118 11 [1,7,0,0,6,10,9,4,0,0,0,3,2] [] Required := by
  refine priced 10002 [(1111,p 0x36daa5250252712930d2c418820c2),(556,p 0x36daa5250252712930d24318818c2)] ?_
  decide +kernel

theorem step76649 : Forces 14 118 12 [1,7,0,0,6,0,9,4,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step124559 : Forces 14 118 13 [1,7,11,0,6,0,9,4,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step124560 : Forces 14 118 13 [1,7,11,12,6,0,9,4,10,0,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step124561 : Forces 14 118 13 [1,7,11,0,6,12,9,4,10,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step124562 : Forces 14 118 13 [1,7,11,0,6,0,9,4,10,12,0,3,2] [] Required := by
  refine priced 9999 [(638,p 0xd9ab50d5a46ad054931488c41852082902),(213,p 0xd9ab50d5a462d04c831468a41852082902),(426,p 0x2108)] ?_
  decide +kernel

theorem step124563 : Forces 14 118 13 [1,7,11,0,6,0,9,4,10,0,12,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step76650 : Forces 14 118 12 [1,7,11,0,6,0,9,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step124559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124560⟩, True.intro⟩, step124561⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124562⟩, step124563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76651 : Forces 14 118 12 [1,7,0,11,6,0,9,4,10,0,0,3,2] [] Required := by
  refine priced 33 [(2,p 0x36d9aa48d520528e4c9314418834518828c2),(1,p 0x1b6ca524529044831431882c518828c2),(1,p 0x1b294a1a318a24318818c2)] ?_
  decide +kernel

theorem step76652 : Forces 14 118 12 [1,7,0,0,6,11,9,4,10,0,0,3,2] [] Required := by
  refine priced 10006 [(556,p 0x1b6cd5246a90294714a31134518828c2),(1111,p 0x36a94a48b24318818c2)] ?_
  decide +kernel

theorem step76653 : Forces 14 118 12 [1,7,0,0,6,0,9,4,10,11,0,3,2] [] Required := by
  refine priced 9999 [(638,p 0x1b356a1ab48d5a0a92629134518828c2),(213,p 0x1b356a1ab48c5a0990628d2c518828c2),(426,p 0x1218c6)] ?_
  decide +kernel

theorem step76654 : Forces 14 118 12 [1,7,0,0,6,0,9,4,10,0,11,3,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step40030 : Forces 14 118 11 [1,7,0,0,6,0,9,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step76649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76650⟩, step76651⟩, True.intro⟩, step76652⟩, True.intro⟩, True.intro⟩, True.intro⟩, step76653⟩, step76654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76655 : Forces 14 118 12 [1,7,0,0,6,0,9,4,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step124564 : Forces 14 118 13 [1,7,11,0,6,0,9,4,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step124565 : Forces 14 118 13 [1,7,11,12,6,0,9,4,0,10,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step124566 : Forces 14 118 13 [1,7,11,0,6,12,9,4,0,10,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step124567 : Forces 14 118 13 [1,7,11,0,6,0,9,4,12,10,0,3,2] [] Required := by
  refine priced 9999 [(638,p 0xd9ab50d5a46ad054931488c41852082902),(213,p 0xd9ab50d5a462d04c831468a41852082902),(426,p 0x2108)] ?_
  decide +kernel

theorem step171780 : Forces 14 118 15 [1,7,11,0,6,0,9,4,0,10,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c831478c41852082902),(2,p 0x54a4a04a4e44731468841842082102),(2,p 0x264a503c63142108)] ?_
  decide +kernel

theorem step171781 : Forces 14 118 15 [1,7,11,14,6,0,9,4,0,10,12,3,2] [] Required := by
  refine collision 2 4 9 12 25 ?_
  decide +kernel

theorem step171782 : Forces 14 118 15 [1,7,11,0,6,14,9,4,0,10,12,3,2] [] Required := by
  refine collision 5 8 9 13 27 ?_
  decide +kernel

theorem step171783 : Forces 14 118 15 [1,7,11,0,6,0,9,4,14,10,12,3,2] [] Required := by
  refine collision 6 9 9 13 27 ?_
  decide +kernel

theorem step156587 : Forces 14 118 14 [1,7,11,0,6,0,9,4,0,10,12,3,2] [] Required := by
  refine splitGap ?_ step171780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171781⟩, True.intro⟩, step171782⟩, True.intro⟩, True.intro⟩, step171783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124568 : Forces 14 118 13 [1,7,11,0,6,0,9,4,0,10,12,3,2] [] Required := by
  refine advance 6 8 ?_ step156587
  decide +kernel

theorem step76656 : Forces 14 118 12 [1,7,11,0,6,0,9,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step124564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124565⟩, True.intro⟩, step124566⟩, True.intro⟩, True.intro⟩, step124567⟩, True.intro⟩, step124568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76657 : Forces 14 118 12 [1,7,0,11,6,0,9,4,0,10,0,3,2] [] Required := by
  refine priced 10002 [(465,p 0x366ad46cd4a0524e4c8314418834518828c2),(233,p 0x366ad45ca4a0524e44831431882c518828c2),(465,p 0x366ad454a4a04a4e44831431882c418820c2)] ?_
  decide +kernel

theorem step76658 : Forces 14 118 12 [1,7,0,0,6,11,9,4,0,10,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x1b356a2a5250292712930d2c418820c2),(417,p 0xd9ab515292812938d24418820c2),(417,p 0xd9ab515292812938d24318818c2)] ?_
  decide +kernel

theorem step76659 : Forces 14 118 12 [1,7,0,0,6,0,9,4,11,10,0,3,2] [] Required := by
  refine priced 9999 [(638,p 0x1b356a1ab48d5a0a92629134518828c2),(213,p 0x1b356a1ab48c5a0990628d2c518828c2),(426,p 0x1218c6)] ?_
  decide +kernel

theorem step124569 : Forces 14 118 13 [1,7,0,0,6,0,9,4,0,10,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step124570 : Forces 14 118 13 [1,7,12,0,6,0,9,4,0,10,11,3,2] [] Required := by
  refine priced 3 [(1,p 0xa92940f18c5162106)] ?_
  decide +kernel

theorem step179897 : Forces 14 118 16 [1,7,0,12,6,0,9,4,0,10,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step186219 : Forces 14 118 18 [1,7,15,12,6,0,9,4,0,10,11,3,2] [17] Required := by
  refine priced 58 [(4,p 0xd96940a49c99062873103186),(2,p 0x54a4a04a4e4473143188),(2,p 0x1325281e318a)] ?_
  decide +kernel

theorem step186220 : Forces 14 118 18 [1,7,15,12,6,17,9,4,0,10,11,3,2] [] Required := by
  refine collision 5 7 9 13 26 ?_
  decide +kernel

theorem step186221 : Forces 14 118 18 [1,7,15,12,6,0,9,4,17,10,11,3,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step184369 : Forces 14 118 17 [1,7,15,12,6,0,9,4,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step186219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186220⟩, True.intro⟩, True.intro⟩, step186221⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179898 : Forces 14 118 16 [1,7,15,12,6,0,9,4,0,10,11,3,2] [] Required := by
  refine advance 10 13 ?_ step184369
  decide +kernel

theorem step179899 : Forces 14 118 16 [1,7,0,12,6,15,9,4,0,10,11,3,2] [] Required := by
  refine collision 5 7 9 12 24 ?_
  decide +kernel

theorem step179900 : Forces 14 118 16 [1,7,0,12,6,0,9,4,15,10,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step171784 : Forces 14 118 15 [1,7,0,12,6,0,9,4,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step179897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179898⟩, True.intro⟩, True.intro⟩, step179899⟩, True.intro⟩, True.intro⟩, step179900⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156588 : Forces 14 118 14 [1,7,0,12,6,0,9,4,0,10,11,3,2] [] Required := by
  refine advance 10 12 ?_ step171784
  decide +kernel

theorem step124571 : Forces 14 118 13 [1,7,0,12,6,0,9,4,0,10,11,3,2] [] Required := by
  refine advance 6 8 ?_ step156588
  decide +kernel

theorem step124572 : Forces 14 118 13 [1,7,0,0,6,12,9,4,0,10,11,3,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step124573 : Forces 14 118 13 [1,7,0,0,6,0,9,4,12,10,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step76660 : Forces 14 118 12 [1,7,0,0,6,0,9,4,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step124569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124570⟩, step124571⟩, True.intro⟩, step124572⟩, True.intro⟩, True.intro⟩, step124573⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40031 : Forces 14 118 11 [1,7,0,0,6,0,9,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step76655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76656⟩, step76657⟩, True.intro⟩, step76658⟩, True.intro⟩, True.intro⟩, step76659⟩, True.intro⟩, step76660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40032 : Forces 14 118 11 [1,7,0,0,6,0,9,4,0,0,10,3,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step21440 : Forces 14 118 10 [1,7,0,0,6,0,9,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step40026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40027⟩, step40028⟩, True.intro⟩, step40029⟩, True.intro⟩, True.intro⟩, step40030⟩, step40031⟩, step40032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40033 : Forces 14 118 11 [1,7,0,0,6,0,0,4,9,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a990628f34518828c2),(2,p 0xdb6529229482688e628d24418820c2),(2,p 0x1b294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step76661 : Forces 14 118 12 [1,7,10,0,6,0,0,4,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step76662 : Forces 14 118 12 [1,7,10,11,6,0,0,4,9,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step76663 : Forces 14 118 12 [1,7,10,0,6,11,0,4,9,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step124574 : Forces 14 118 13 [1,7,10,0,6,0,11,4,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step124575 : Forces 14 118 13 [1,7,10,12,6,0,11,4,9,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step124576 : Forces 14 118 13 [1,7,10,0,6,12,11,4,9,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step124577 : Forces 14 118 13 [1,7,10,0,6,0,11,4,9,12,0,3,2] [] Required := by
  refine priced 9999 [(638,p 0xd9ab50d5a46ad054931488c41852082902),(213,p 0xd9ab50d5a462d04c831468a41852082902),(426,p 0x2108)] ?_
  decide +kernel

theorem step124578 : Forces 14 118 13 [1,7,10,0,6,0,11,4,9,0,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step76664 : Forces 14 118 12 [1,7,10,0,6,0,11,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step124574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124575⟩, True.intro⟩, step124576⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124577⟩, step124578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76665 : Forces 14 118 12 [1,7,10,0,6,0,0,4,9,11,0,3,2] [] Required := by
  refine priced 10003 [(149,p 0x366ad435691ab41554931488c41862083102),(597,p 0x366ad435691ab4154c931478c41852082902),(150,p 0x1b356a16b4954c831468a41852082902)] ?_
  decide +kernel

theorem step76666 : Forces 14 118 12 [1,7,10,0,6,0,0,4,9,0,11,3,2] [] Required := by
  refine priced 10004 [(690,p 0x1b35491aa4154c931478c41852082902),(344,p 0x529444f18c5162106),(345,p 0x529444d18c5162106),(345,p 0x14a5113463142108)] ?_
  decide +kernel

theorem step40034 : Forces 14 118 11 [1,7,10,0,6,0,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step76661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76662⟩, True.intro⟩, step76663⟩, step76664⟩, True.intro⟩, True.intro⟩, step76665⟩, step76666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40035 : Forces 14 118 11 [1,7,0,10,6,0,0,4,9,0,0,3,2] [] Required := by
  refine priced 10003 [(291,p 0x6db35491aa4154c9314418834618830c2),(407,p 0x6db35491aa4154c9314418834518828c2),(116,p 0x6d9294914a41344731431882c518828c2),(349,p 0x1b294a22318c24318818c2)] ?_
  decide +kernel

theorem step40036 : Forces 14 118 11 [1,7,0,0,6,10,0,4,9,0,0,3,2] [] Required := by
  refine priced 10006 [(102,p 0x6db35491aa41728e614729134618830c2),(507,p 0x6db35491aa41524e612729134618830c2),(102,p 0x6db35491aa41524e612728d34518828c2),(457,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step76667 : Forces 14 118 12 [1,7,0,0,6,0,10,4,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step124579 : Forces 14 118 13 [1,7,11,0,6,0,10,4,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step124580 : Forces 14 118 13 [1,7,11,12,6,0,10,4,9,0,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step124581 : Forces 14 118 13 [1,7,11,0,6,12,10,4,9,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step124582 : Forces 14 118 13 [1,7,11,0,6,0,10,4,9,12,0,3,2] [] Required := by
  refine priced 9999 [(638,p 0xd9ab50d5a46ad054931488c41852082902),(213,p 0xd9ab50d5a462d04c831468a41852082902),(426,p 0x2108)] ?_
  decide +kernel

theorem step124583 : Forces 14 118 13 [1,7,11,0,6,0,10,4,9,0,12,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step76668 : Forces 14 118 12 [1,7,11,0,6,0,10,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step124579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124580⟩, True.intro⟩, step124581⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124582⟩, step124583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76669 : Forces 14 118 12 [1,7,0,11,6,0,10,4,9,0,0,3,2] [] Required := by
  refine priced 33 [(2,p 0x36d9aa48d520528e4c9314418834518828c2),(1,p 0x1b6ca524529044831431882c518828c2),(1,p 0x1b294a1a318a24318818c2)] ?_
  decide +kernel

theorem step76670 : Forces 14 118 12 [1,7,0,0,6,11,10,4,9,0,0,3,2] [] Required := by
  refine priced 10006 [(556,p 0x1b6cd5246a90294714a31134518828c2),(1111,p 0x36a94a48b24318818c2)] ?_
  decide +kernel

theorem step76671 : Forces 14 118 12 [1,7,0,0,6,0,10,4,9,11,0,3,2] [] Required := by
  refine priced 9999 [(638,p 0x1b356a1ab48d5a0a92629134518828c2),(213,p 0x1b356a1ab48c5a0990628d2c518828c2),(426,p 0x1218c6)] ?_
  decide +kernel

theorem step76672 : Forces 14 118 12 [1,7,0,0,6,0,10,4,9,0,11,3,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step40037 : Forces 14 118 11 [1,7,0,0,6,0,10,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step76667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76668⟩, step76669⟩, True.intro⟩, step76670⟩, True.intro⟩, True.intro⟩, True.intro⟩, step76671⟩, step76672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40038 : Forces 14 118 11 [1,7,0,0,6,0,0,4,9,10,0,3,2] [] Required := by
  refine priced 10002 [(182,p 0x6cd5a86ad235682ea94629134618830c2),(182,p 0x6cd5a86ad235682aa92629134618830c2),(545,p 0x6cd5a86ad22d682a990628d2c518828c2)] ?_
  decide +kernel

theorem step40039 : Forces 14 118 11 [1,7,0,0,6,0,0,4,9,0,10,3,2] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step21441 : Forces 14 118 10 [1,7,0,0,6,0,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step40033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40034⟩, step40035⟩, True.intro⟩, step40036⟩, step40037⟩, True.intro⟩, True.intro⟩, step40038⟩, step40039⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
