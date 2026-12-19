import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step35594 : Forces 14 118 11 [1,4,0,7,0,0,0,3,9,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step35595 : Forces 14 118 11 [1,4,10,7,0,0,0,3,9,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xdaa529229482689a2948),(2,p 0x6d529492269a2948)] ?_
  decide +kernel

theorem step67611 : Forces 14 118 12 [1,4,0,7,10,0,0,3,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step67612 : Forces 14 118 12 [1,4,11,7,10,0,0,3,9,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a99062873103186),(2,p 0x6db294914a4134473143188),(2,p 0x6ca52889e318a)] ?_
  decide +kernel

theorem step67613 : Forces 14 118 12 [1,4,0,7,10,11,0,3,9,0,0,6,2] [] Required := by
  refine priced 5001 [(373,p 0x36d9aa48d520a92730939441c834618830c2),(75,p 0x6d529492641cc2c418820c2)] ?_
  decide +kernel

theorem step150878 : Forces 14 118 14 [1,4,0,7,10,0,11,3,9,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step150879 : Forces 14 118 14 [1,4,13,7,10,0,11,3,9,0,0,6,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step150880 : Forces 14 118 14 [1,4,0,7,10,13,11,3,9,0,0,6,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step150881 : Forces 14 118 14 [1,4,0,7,10,0,11,3,9,13,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step177781 : Forces 14 118 16 [1,4,0,7,10,0,11,3,9,0,13,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step177782 : Forces 14 118 16 [1,4,15,7,10,0,11,3,9,0,13,6,2] [] Required := by
  refine collision 1 3 10 12 19 ?_
  decide +kernel

theorem step177783 : Forces 14 118 16 [1,4,0,7,10,15,11,3,9,0,13,6,2] [] Required := by
  refine priced 50 [(3,p 0xd9aa48d5205a8e34618830c2),(2,p 0x5ca52452902c418820c2)] ?_
  decide +kernel

theorem step177784 : Forces 14 118 16 [1,4,0,7,10,0,11,3,9,15,13,6,2] [] Required := by
  refine priced 10 [(1,p 0x4c831441882c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step168448 : Forces 14 118 15 [1,4,0,7,10,0,11,3,9,0,13,6,2] [] Required := by
  refine splitGap ?_ step177781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177782⟩, True.intro⟩, True.intro⟩, step177783⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177784⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150882 : Forces 14 118 14 [1,4,0,7,10,0,11,3,9,0,13,6,2] [] Required := by
  refine advance 6 8 ?_ step168448
  decide +kernel

theorem step114064 : Forces 14 118 13 [1,4,0,7,10,0,11,3,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step150878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150879⟩, True.intro⟩, True.intro⟩, step150880⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150881⟩, step150882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67614 : Forces 14 118 12 [1,4,0,7,10,0,11,3,9,0,0,6,2] [] Required := by
  refine advance 7 9 ?_ step114064
  decide +kernel

theorem step67615 : Forces 14 118 12 [1,4,0,7,10,0,0,3,9,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step67616 : Forces 14 118 12 [1,4,0,7,10,0,0,3,9,0,11,6,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step35596 : Forces 14 118 11 [1,4,0,7,10,0,0,3,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step67611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67612⟩, True.intro⟩, True.intro⟩, step67613⟩, step67614⟩, True.intro⟩, True.intro⟩, step67615⟩, step67616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67617 : Forces 14 118 12 [1,4,0,7,0,10,0,3,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step67618 : Forces 14 118 12 [1,4,11,7,0,10,0,3,9,0,0,6,2] [] Required := by
  refine priced 10001 [(1429,p 0x6d7294914a41320e61a3148),(1428,p 0x1b54a524529020e71a2948)] ?_
  decide +kernel

theorem step67619 : Forces 14 118 12 [1,4,0,7,11,10,0,3,9,0,0,6,2] [] Required := by
  refine priced 5001 [(373,p 0x36d9aa48d520a92730939441c834618830c2),(75,p 0x6d529492641cc2c418820c2)] ?_
  decide +kernel

theorem step67620 : Forces 14 118 12 [1,4,0,7,0,10,11,3,9,0,0,6,2] [] Required := by
  refine priced 9997 [(370,p 0x36d9aa48d5205a8e294626494834618830c2),(371,p 0xdb6529229481e314824418820c2),(555,p 0xdae529229481a314824418820c2),(741,p 0x5ad6)] ?_
  decide +kernel

theorem step67621 : Forces 14 118 12 [1,4,0,7,0,10,0,3,9,11,0,6,2] [] Required := by
  refine priced 10002 [(38,p 0x366ad435691ab41728e622414834618830c2),(537,p 0x366ad435691ab41528e622414834618830c2),(38,p 0x366ad435691ab41528e62241482c518828c2),(153,p 0x366ad4316916b41524e61a314824418820c2),(307,p 0xd96b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step150883 : Forces 14 118 14 [1,4,0,7,0,10,0,3,9,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step150884 : Forces 14 118 14 [1,4,13,7,0,10,0,3,9,0,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step150885 : Forces 14 118 14 [1,4,0,7,13,10,0,3,9,0,11,6,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(185,p 0x1529492641cc24418820c2)] ?_
  decide +kernel

theorem step150886 : Forces 14 118 14 [1,4,0,7,0,10,13,3,9,0,11,6,2] [] Required := by
  refine priced 42 [(2,p 0xd9aa48d5205a8e294626414834618830c2),(3,p 0x2e529229481a314824418820c2)] ?_
  decide +kernel

theorem step150887 : Forces 14 118 14 [1,4,0,7,0,10,0,3,9,13,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step114065 : Forces 14 118 13 [1,4,0,7,0,10,0,3,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step150883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150884⟩, True.intro⟩, step150885⟩, True.intro⟩, step150886⟩, True.intro⟩, True.intro⟩, step150887⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67622 : Forces 14 118 12 [1,4,0,7,0,10,0,3,9,0,11,6,2] [] Required := by
  refine advance 7 9 ?_ step114065
  decide +kernel

theorem step35597 : Forces 14 118 11 [1,4,0,7,0,10,0,3,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step67617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67618⟩, True.intro⟩, step67619⟩, True.intro⟩, step67620⟩, True.intro⟩, True.intro⟩, step67621⟩, step67622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35598 : Forces 14 118 11 [1,4,0,7,0,0,10,3,9,0,0,6,2] [] Required := by
  refine priced 10001 [(128,p 0x6db35491aa40b51caa6494834618830c2),(385,p 0x6db35491aa40a51c9a6414834518828c2),(769,p 0x36b94a48a52089a294824418820c2),(256,p 0x2d6b1a294a),(385,p 0xb5ac294a)] ?_
  decide +kernel

theorem step35599 : Forces 14 118 11 [1,4,0,7,0,0,0,3,9,10,0,6,2] [] Required := by
  refine priced 10001 [(523,p 0x6cd5a86ad235682eaa6414834618830c2),(163,p 0x6cd5a86ad235682a99a31482c518828c2),(115,p 0x1b2d6a2689a294824418820c2),(147,p 0x356b2689a294824418820c2),(114,p 0x356b22696294824418820c2)] ?_
  decide +kernel

theorem step67623 : Forces 14 118 12 [1,4,0,7,0,0,0,3,9,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step67624 : Forces 14 118 12 [1,4,11,7,0,0,0,3,9,0,10,6,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step67625 : Forces 14 118 12 [1,4,0,7,11,0,0,3,9,0,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step150888 : Forces 14 118 14 [1,4,0,7,0,11,0,3,9,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step150889 : Forces 14 118 14 [1,4,13,7,0,11,0,3,9,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step168449 : Forces 14 118 15 [1,4,0,7,13,11,0,3,9,0,10,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step168450 : Forces 14 118 15 [1,4,14,7,13,11,0,3,9,0,10,6,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step177785 : Forces 14 118 16 [1,4,0,7,13,11,14,3,9,0,10,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step177786 : Forces 14 118 16 [1,4,15,7,13,11,14,3,9,0,10,6,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step177787 : Forces 14 118 16 [1,4,0,7,13,11,14,3,9,15,10,6,2] [] Required := by
  refine collision 3 6 9 12 31 ?_
  decide +kernel

theorem step168451 : Forces 14 118 15 [1,4,0,7,13,11,14,3,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step177785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177787⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168452 : Forces 14 118 15 [1,4,0,7,13,11,0,3,9,14,10,6,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step150890 : Forces 14 118 14 [1,4,0,7,13,11,0,3,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step168449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168450⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168451⟩, True.intro⟩, True.intro⟩, step168452⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150891 : Forces 14 118 14 [1,4,0,7,0,11,13,3,9,0,10,6,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step150892 : Forces 14 118 14 [1,4,0,7,0,11,0,3,9,13,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step114066 : Forces 14 118 13 [1,4,0,7,0,11,0,3,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step150888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150889⟩, True.intro⟩, step150890⟩, True.intro⟩, step150891⟩, True.intro⟩, True.intro⟩, step150892⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67626 : Forces 14 118 12 [1,4,0,7,0,11,0,3,9,0,10,6,2] [] Required := by
  refine advance 7 9 ?_ step114066
  decide +kernel

theorem step150893 : Forces 14 118 14 [1,4,0,7,0,0,11,3,9,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step150894 : Forces 14 118 14 [1,4,13,7,0,0,11,3,9,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step177788 : Forces 14 118 16 [1,4,0,7,13,0,11,3,9,0,10,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step177789 : Forces 14 118 16 [1,4,15,7,13,0,11,3,9,0,10,6,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step185739 : Forces 14 118 18 [1,4,0,7,13,15,11,3,9,0,10,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185740 : Forces 14 118 18 [1,4,17,7,13,15,11,3,9,0,10,6,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step185741 : Forces 14 118 18 [1,4,0,7,13,15,11,3,9,17,10,6,2] [] Required := by
  refine collision 3 6 9 13 35 ?_
  decide +kernel

theorem step183385 : Forces 14 118 17 [1,4,0,7,13,15,11,3,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step185739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185740⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185741⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177790 : Forces 14 118 16 [1,4,0,7,13,15,11,3,9,0,10,6,2] [] Required := by
  refine advance 10 12 ?_ step183385
  decide +kernel

theorem step177791 : Forces 14 118 16 [1,4,0,7,13,0,11,3,9,15,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step168453 : Forces 14 118 15 [1,4,0,7,13,0,11,3,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step177788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177789⟩, True.intro⟩, True.intro⟩, step177790⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177791⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150895 : Forces 14 118 14 [1,4,0,7,13,0,11,3,9,0,10,6,2] [] Required := by
  refine advance 6 8 ?_ step168453
  decide +kernel

theorem step150896 : Forces 14 118 14 [1,4,0,7,0,13,11,3,9,0,10,6,2] [] Required := by
  refine priced 10006 [(455,p 0x6cd5246a902d4726414834518828c2),(909,p 0x2e529229481a294824418820c2),(1363,p 0x294a)] ?_
  decide +kernel

theorem step150897 : Forces 14 118 14 [1,4,0,7,0,0,11,3,9,13,10,6,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step114067 : Forces 14 118 13 [1,4,0,7,0,0,11,3,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step150893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150894⟩, True.intro⟩, step150895⟩, step150896⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150897⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67627 : Forces 14 118 12 [1,4,0,7,0,0,11,3,9,0,10,6,2] [] Required := by
  refine advance 7 9 ?_ step114067
  decide +kernel

theorem step67628 : Forces 14 118 12 [1,4,0,7,0,0,0,3,9,11,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step35600 : Forces 14 118 11 [1,4,0,7,0,0,0,3,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step67623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67624⟩, True.intro⟩, step67625⟩, step67626⟩, step67627⟩, True.intro⟩, True.intro⟩, step67628⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18891 : Forces 14 118 10 [1,4,0,7,0,0,0,3,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step35594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35595⟩, True.intro⟩, step35596⟩, step35597⟩, step35598⟩, True.intro⟩, True.intro⟩, step35599⟩, step35600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35601 : Forces 14 118 11 [1,4,0,7,0,0,0,3,0,9,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a2394834518828c2),(2,p 0xd9ab51529282689e314824418820c2),(2,p 0x6ad64c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step35602 : Forces 14 118 11 [1,4,10,7,0,0,0,3,0,9,0,6,2] [] Required := by
  refine priced 10001 [(444,p 0x6cd5a8b96941545118a40a51852882942),(112,p 0x6cd5a8b96941544f18a40a51852882942),(333,p 0x6cd5a8a94941544f18a40a51852882942),(111,p 0x6cd5a8a94941544d14a40a51852882942),(444,p 0xd9ab51529282689a2948),(223,p 0x16b5952528226962948)] ?_
  decide +kernel

theorem step35603 : Forces 14 118 11 [1,4,0,7,10,0,0,3,0,9,0,6,2] [] Required := by
  refine priced 17 [(1,p 0x6cd5a8d9894154c8314418834518828c2),(1,p 0x6cd5a8a94941344731431882c418820c2)] ?_
  decide +kernel

theorem step35604 : Forces 14 118 11 [1,4,0,7,0,10,0,3,0,9,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step67629 : Forces 14 118 12 [1,4,0,7,0,0,10,3,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step67630 : Forces 14 118 12 [1,4,11,7,0,0,10,3,0,9,0,6,2] [] Required := by
  refine priced 10001 [(120,p 0x366ad45ca4a0524e45118a40a51852882942),(241,p 0x366ad45ca4a0524e44f18a40a51852882942),(121,p 0x366ad454a4a0524e44f18a40a51852882942),(602,p 0x6cd5a8a94940949c89e3148),(362,p 0x6cd5a8a94940949c89a2948),(964,p 0x5ad64c94a07962948)] ?_
  decide +kernel

theorem step67631 : Forces 14 118 12 [1,4,0,7,11,0,10,3,0,9,0,6,2] [] Required := by
  refine priced 10000 [(312,p 0x366ad46cc4a0524e4c831441882c518828c2),(313,p 0x366ad464b4a0524e4c831441882c518828c2),(625,p 0x366ad454a4a04a4e44731431882c418820c2)] ?_
  decide +kernel

theorem step67632 : Forces 14 118 12 [1,4,0,7,0,11,10,3,0,9,0,6,2] [] Required := by
  refine priced 10001 [(267,p 0x366ad46cd4a05a4e292626414834618830c2),(133,p 0x366ad45ca4a0524e25262239482c518828c2),(933,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step67633 : Forces 14 118 12 [1,4,0,7,0,0,10,3,11,9,0,6,2] [] Required := by
  refine priced 8 [(1,p 0x1b356a16b48b5a09a231482c518820c2)] ?_
  decide +kernel

theorem step67634 : Forces 14 118 12 [1,4,0,7,0,0,10,3,0,9,11,6,2] [] Required := by
  refine priced 4998 [(128,p 0xd9a940b49c9a241482c518828c2),(577,p 0xa94940949c89e314824418820c2),(64,p 0xa94940949c89a294824418820c2),(513,p 0x294a)] ?_
  decide +kernel

theorem step35605 : Forces 14 118 11 [1,4,0,7,0,0,10,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step67629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67630⟩, True.intro⟩, step67631⟩, step67632⟩, True.intro⟩, True.intro⟩, step67633⟩, True.intro⟩, step67634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35606 : Forces 14 118 11 [1,4,0,7,0,0,0,3,10,9,0,6,2] [] Required := by
  refine priced 10001 [(523,p 0x6cd5a86ad235682eaa6414834618830c2),(163,p 0x6cd5a86ad235682a99a31482c518828c2),(115,p 0x1b2d6a2689a294824418820c2),(147,p 0x356b2689a294824418820c2),(114,p 0x356b22696294824418820c2)] ?_
  decide +kernel

theorem step35607 : Forces 14 118 11 [1,4,0,7,0,0,0,3,0,9,10,6,2] [] Required := by
  refine priced 9996 [(370,p 0x1b35282a9a241482c518828c2),(741,p 0x1529282689e314824418820c2),(370,p 0x1529282289a314824418820c2)] ?_
  decide +kernel

theorem step18892 : Forces 14 118 10 [1,4,0,7,0,0,0,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step35601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35602⟩, True.intro⟩, step35603⟩, step35604⟩, step35605⟩, True.intro⟩, step35606⟩, True.intro⟩, step35607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35608 : Forces 14 118 11 [1,4,0,7,0,0,0,3,0,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a9a2394834518828c2),(2,p 0x6d529282689e314824418820c2),(2,p 0x154c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step35609 : Forces 14 118 11 [1,4,10,7,0,0,0,3,0,0,9,6,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step35610 : Forces 14 118 11 [1,4,0,7,10,0,0,3,0,0,9,6,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step67635 : Forces 14 118 12 [1,4,0,7,0,10,0,3,0,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step67636 : Forces 14 118 12 [1,4,11,7,0,10,0,3,0,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step114068 : Forces 14 118 13 [1,4,0,7,11,10,0,3,0,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step114069 : Forces 14 118 13 [1,4,12,7,11,10,0,3,0,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step114070 : Forces 14 118 13 [1,4,0,7,11,10,12,3,0,0,9,6,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step114071 : Forces 14 118 13 [1,4,0,7,11,10,0,3,12,0,9,6,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step114072 : Forces 14 118 13 [1,4,0,7,11,10,0,3,0,12,9,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step67637 : Forces 14 118 12 [1,4,0,7,11,10,0,3,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step114068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114069⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114070⟩, True.intro⟩, step114071⟩, step114072⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114073 : Forces 14 118 13 [1,4,0,7,0,10,11,3,0,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step114074 : Forces 14 118 13 [1,4,12,7,0,10,11,3,0,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step150898 : Forces 14 118 14 [1,4,0,7,12,10,11,3,0,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step150899 : Forces 14 118 14 [1,4,13,7,12,10,11,3,0,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step186584 : Forces 14 118 19 [1,4,0,7,12,10,11,3,13,0,9,6,2] [18] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186585 : Forces 14 118 19 [1,4,18,7,12,10,11,3,13,0,9,6,2] [] Required := by
  refine collision 2 5 5 9 37 ?_
  decide +kernel

theorem step186586 : Forces 14 118 19 [1,4,0,7,12,10,11,3,13,18,9,6,2] [] Required := by
  refine collision 4 7 9 12 33 ?_
  decide +kernel

theorem step185742 : Forces 14 118 18 [1,4,0,7,12,10,11,3,13,0,9,6,2] [] Required := by
  refine splitGap ?_ step186584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186585⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186586⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183386 : Forces 14 118 17 [1,4,0,7,12,10,11,3,13,0,9,6,2] [] Required := by
  refine advance 10 13 ?_ step185742
  decide +kernel

theorem step177792 : Forces 14 118 16 [1,4,0,7,12,10,11,3,13,0,9,6,2] [] Required := by
  refine advance 7 9 ?_ step183386
  decide +kernel

theorem step168454 : Forces 14 118 15 [1,4,0,7,12,10,11,3,13,0,9,6,2] [] Required := by
  refine advance 10 12 ?_ step177792
  decide +kernel

theorem step150900 : Forces 14 118 14 [1,4,0,7,12,10,11,3,13,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step168454
  decide +kernel

theorem step150901 : Forces 14 118 14 [1,4,0,7,12,10,11,3,0,13,9,6,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step114075 : Forces 14 118 13 [1,4,0,7,12,10,11,3,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step150898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150899⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150900⟩, step150901⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114076 : Forces 14 118 13 [1,4,0,7,0,10,11,3,12,0,9,6,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step114077 : Forces 14 118 13 [1,4,0,7,0,10,11,3,0,12,9,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step67638 : Forces 14 118 12 [1,4,0,7,0,10,11,3,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step114073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114074⟩, True.intro⟩, step114075⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114076⟩, step114077⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114078 : Forces 14 118 13 [1,4,0,7,0,10,0,3,11,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step114079 : Forces 14 118 13 [1,4,12,7,0,10,0,3,11,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step150902 : Forces 14 118 14 [1,4,0,7,12,10,0,3,11,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step150903 : Forces 14 118 14 [1,4,13,7,12,10,0,3,11,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step186587 : Forces 14 118 19 [1,4,0,7,12,10,13,3,11,0,9,6,2] [18] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186588 : Forces 14 118 19 [1,4,18,7,12,10,13,3,11,0,9,6,2] [] Required := by
  refine collision 2 5 5 9 37 ?_
  decide +kernel

theorem step186589 : Forces 14 118 19 [1,4,0,7,12,10,13,3,11,18,9,6,2] [] Required := by
  refine collision 4 7 9 13 35 ?_
  decide +kernel

theorem step185743 : Forces 14 118 18 [1,4,0,7,12,10,13,3,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step186587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186589⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183387 : Forces 14 118 17 [1,4,0,7,12,10,13,3,11,0,9,6,2] [] Required := by
  refine advance 10 13 ?_ step185743
  decide +kernel

theorem step177793 : Forces 14 118 16 [1,4,0,7,12,10,13,3,11,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step183387
  decide +kernel

theorem step168455 : Forces 14 118 15 [1,4,0,7,12,10,13,3,11,0,9,6,2] [] Required := by
  refine advance 10 12 ?_ step177793
  decide +kernel

theorem step150904 : Forces 14 118 14 [1,4,0,7,12,10,13,3,11,0,9,6,2] [] Required := by
  refine advance 7 9 ?_ step168455
  decide +kernel

theorem step150905 : Forces 14 118 14 [1,4,0,7,12,10,0,3,11,13,9,6,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step114080 : Forces 14 118 13 [1,4,0,7,12,10,0,3,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step150902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150903⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150904⟩, True.intro⟩, True.intro⟩, step150905⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114081 : Forces 14 118 13 [1,4,0,7,0,10,12,3,11,0,9,6,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step114082 : Forces 14 118 13 [1,4,0,7,0,10,0,3,11,12,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step67639 : Forces 14 118 12 [1,4,0,7,0,10,0,3,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step114078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114079⟩, True.intro⟩, step114080⟩, True.intro⟩, step114081⟩, True.intro⟩, True.intro⟩, step114082⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67640 : Forces 14 118 12 [1,4,0,7,0,10,0,3,0,11,9,6,2] [] Required := by
  refine priced 50 [(2,p 0xd9a941524e622414834518828c2),(4,p 0xa94941320e61e314824418820c2),(1,p 0xa94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step35611 : Forces 14 118 11 [1,4,0,7,0,10,0,3,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step67635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67636⟩, True.intro⟩, step67637⟩, True.intro⟩, step67638⟩, True.intro⟩, step67639⟩, step67640⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67641 : Forces 14 118 12 [1,4,0,7,0,0,10,3,0,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step67642 : Forces 14 118 12 [1,4,11,7,0,0,10,3,0,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step114083 : Forces 14 118 13 [1,4,0,7,11,0,10,3,0,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step114084 : Forces 14 118 13 [1,4,12,7,11,0,10,3,0,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step168456 : Forces 14 118 15 [1,4,0,7,11,12,10,3,0,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step168457 : Forces 14 118 15 [1,4,14,7,11,12,10,3,0,0,9,6,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step168458 : Forces 14 118 15 [1,4,0,7,11,12,10,3,14,0,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step168459 : Forces 14 118 15 [1,4,0,7,11,12,10,3,0,14,9,6,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step150906 : Forces 14 118 14 [1,4,0,7,11,12,10,3,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step168456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168457⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168458⟩, step168459⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114085 : Forces 14 118 13 [1,4,0,7,11,12,10,3,0,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step150906
  decide +kernel

theorem step114086 : Forces 14 118 13 [1,4,0,7,11,0,10,3,12,0,9,6,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step168460 : Forces 14 118 15 [1,4,0,7,11,0,10,3,0,12,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step168461 : Forces 14 118 15 [1,4,14,7,11,0,10,3,0,12,9,6,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step168462 : Forces 14 118 15 [1,4,0,7,11,14,10,3,0,12,9,6,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step168463 : Forces 14 118 15 [1,4,0,7,11,0,10,3,14,12,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step150907 : Forces 14 118 14 [1,4,0,7,11,0,10,3,0,12,9,6,2] [] Required := by
  refine splitGap ?_ step168460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168461⟩, True.intro⟩, True.intro⟩, step168462⟩, True.intro⟩, True.intro⟩, step168463⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114087 : Forces 14 118 13 [1,4,0,7,11,0,10,3,0,12,9,6,2] [] Required := by
  refine advance 6 8 ?_ step150907
  decide +kernel

theorem step67643 : Forces 14 118 12 [1,4,0,7,11,0,10,3,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step114083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114084⟩, True.intro⟩, True.intro⟩, step114085⟩, True.intro⟩, True.intro⟩, step114086⟩, step114087⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114088 : Forces 14 118 13 [1,4,0,7,0,11,10,3,0,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step114089 : Forces 14 118 13 [1,4,12,7,0,11,10,3,0,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step168464 : Forces 14 118 15 [1,4,0,7,12,11,10,3,0,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step168465 : Forces 14 118 15 [1,4,14,7,12,11,10,3,0,0,9,6,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step168466 : Forces 14 118 15 [1,4,0,7,12,11,10,3,14,0,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step168467 : Forces 14 118 15 [1,4,0,7,12,11,10,3,0,14,9,6,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step150908 : Forces 14 118 14 [1,4,0,7,12,11,10,3,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step168464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168465⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168466⟩, step168467⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114090 : Forces 14 118 13 [1,4,0,7,12,11,10,3,0,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step150908
  decide +kernel

theorem step114091 : Forces 14 118 13 [1,4,0,7,0,11,10,3,12,0,9,6,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step114092 : Forces 14 118 13 [1,4,0,7,0,11,10,3,0,12,9,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step67644 : Forces 14 118 12 [1,4,0,7,0,11,10,3,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step114088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114089⟩, True.intro⟩, step114090⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114091⟩, step114092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67645 : Forces 14 118 12 [1,4,0,7,0,0,10,3,11,0,9,6,2] [] Required := by
  refine priced 1 [(1,p 0x529434529418c6)] ?_
  decide +kernel

theorem step67646 : Forces 14 118 12 [1,4,0,7,0,0,10,3,0,11,9,6,2] [] Required := by
  refine priced 4998 [(128,p 0xd9a940b49c9a241482c518828c2),(577,p 0xa94940949c89e314824418820c2),(64,p 0xa94940949c89a294824418820c2),(513,p 0x294a)] ?_
  decide +kernel

theorem step35612 : Forces 14 118 11 [1,4,0,7,0,0,10,3,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step67641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67642⟩, True.intro⟩, step67643⟩, step67644⟩, True.intro⟩, True.intro⟩, step67645⟩, step67646⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67647 : Forces 14 118 12 [1,4,0,7,0,0,0,3,10,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step67648 : Forces 14 118 12 [1,4,11,7,0,0,0,3,10,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step114093 : Forces 14 118 13 [1,4,0,7,11,0,0,3,10,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step114094 : Forces 14 118 13 [1,4,12,7,11,0,0,3,10,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step114095 : Forces 14 118 13 [1,4,0,7,11,12,0,3,10,0,9,6,2] [] Required := by
  refine priced 9999 [(769,p 0xd9aa48d520a92730939441c834618830c2),(257,p 0x41ce1c318818c2)] ?_
  decide +kernel

theorem step114096 : Forces 14 118 13 [1,4,0,7,11,0,12,3,10,0,9,6,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step114097 : Forces 14 118 13 [1,4,0,7,11,0,0,3,10,12,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step67649 : Forces 14 118 12 [1,4,0,7,11,0,0,3,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step114093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114094⟩, True.intro⟩, True.intro⟩, step114095⟩, step114096⟩, True.intro⟩, True.intro⟩, step114097⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114098 : Forces 14 118 13 [1,4,0,7,0,11,0,3,10,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step114099 : Forces 14 118 13 [1,4,12,7,0,11,0,3,10,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step168468 : Forces 14 118 15 [1,4,0,7,12,11,0,3,10,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step168469 : Forces 14 118 15 [1,4,14,7,12,11,0,3,10,0,9,6,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step168470 : Forces 14 118 15 [1,4,0,7,12,11,14,3,10,0,9,6,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step168471 : Forces 14 118 15 [1,4,0,7,12,11,0,3,10,14,9,6,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step150909 : Forces 14 118 14 [1,4,0,7,12,11,0,3,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step168468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168469⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168470⟩, True.intro⟩, True.intro⟩, step168471⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114100 : Forces 14 118 13 [1,4,0,7,12,11,0,3,10,0,9,6,2] [] Required := by
  refine advance 7 9 ?_ step150909
  decide +kernel

theorem step114101 : Forces 14 118 13 [1,4,0,7,0,11,12,3,10,0,9,6,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step114102 : Forces 14 118 13 [1,4,0,7,0,11,0,3,10,12,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step67650 : Forces 14 118 12 [1,4,0,7,0,11,0,3,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step114098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114099⟩, True.intro⟩, step114100⟩, True.intro⟩, step114101⟩, True.intro⟩, True.intro⟩, step114102⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67651 : Forces 14 118 12 [1,4,0,7,0,0,11,3,10,0,9,6,2] [] Required := by
  refine priced 1 [(1,p 0x529434529418c6)] ?_
  decide +kernel

theorem step67652 : Forces 14 118 12 [1,4,0,7,0,0,0,3,10,11,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step35613 : Forces 14 118 11 [1,4,0,7,0,0,0,3,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step67647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67648⟩, True.intro⟩, step67649⟩, step67650⟩, step67651⟩, True.intro⟩, True.intro⟩, step67652⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35614 : Forces 14 118 11 [1,4,0,7,0,0,0,3,0,10,9,6,2] [] Required := by
  refine priced 9996 [(370,p 0x1b35282a9a241482c518828c2),(741,p 0x1529282689e314824418820c2),(370,p 0x1529282289a314824418820c2)] ?_
  decide +kernel

theorem step18893 : Forces 14 118 10 [1,4,0,7,0,0,0,3,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step35608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35609⟩, True.intro⟩, step35610⟩, step35611⟩, step35612⟩, True.intro⟩, step35613⟩, step35614⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18894 : Forces 14 118 10 [1,4,0,0,7,0,0,3,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a990628f34518828c2),(2,p 0x1b6d529282688e628d24418820c2),(2,p 0x1b55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step35615 : Forces 14 118 11 [1,4,9,0,7,0,0,3,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c831478c41852082902),(2,p 0xdb6a94941344731468841842082102),(2,p 0xdaa99294113c63142108)] ?_
  decide +kernel

theorem step35616 : Forces 14 118 11 [1,4,9,10,7,0,0,3,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a99062873103186),(2,p 0xdb6a9494134473143188),(2,p 0x6d54c94a089e318a)] ?_
  decide +kernel

theorem step67653 : Forces 14 118 12 [1,4,9,0,7,10,0,3,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step67654 : Forces 14 118 12 [1,4,9,11,7,10,0,3,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step67655 : Forces 14 118 12 [1,4,9,0,7,10,11,3,0,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step67656 : Forces 14 118 12 [1,4,9,0,7,10,0,3,11,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step114103 : Forces 14 118 13 [1,4,9,0,7,10,0,3,0,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step114104 : Forces 14 118 13 [1,4,9,12,7,10,0,3,0,11,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step114105 : Forces 14 118 13 [1,4,9,0,7,10,12,3,0,11,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step114106 : Forces 14 118 13 [1,4,9,0,7,10,0,3,12,11,0,6,2] [] Required := by
  refine priced 9997 [(312,p 0x1b356a1ab48d5a0a94730939488c41862083102),(469,p 0x1b356a1ab48d5a0a92730939468c41862083102),(625,p 0xb5ac41ce)] ?_
  decide +kernel

theorem step114107 : Forces 14 118 13 [1,4,9,0,7,10,0,3,0,11,12,6,2] [] Required := by
  refine priced 9998 [(204,p 0x6cd4a0a92730839478c41862083102),(612,p 0x5ca4a0990730839468a41852082902),(1837,p 0x992940839c2108)] ?_
  decide +kernel

theorem step67657 : Forces 14 118 12 [1,4,9,0,7,10,0,3,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step114103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114104⟩, True.intro⟩, True.intro⟩, step114105⟩, True.intro⟩, step114106⟩, True.intro⟩, step114107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67658 : Forces 14 118 12 [1,4,9,0,7,10,0,3,0,0,11,6,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step35617 : Forces 14 118 11 [1,4,9,0,7,10,0,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step67653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67654⟩, True.intro⟩, True.intro⟩, step67655⟩, True.intro⟩, step67656⟩, step67657⟩, step67658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35618 : Forces 14 118 11 [1,4,9,0,7,0,10,3,0,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step35619 : Forces 14 118 11 [1,4,9,0,7,0,0,3,10,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step67659 : Forces 14 118 12 [1,4,9,0,7,0,0,3,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step67660 : Forces 14 118 12 [1,4,9,11,7,0,0,3,0,10,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step114108 : Forces 14 118 13 [1,4,9,0,7,11,0,3,0,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step114109 : Forces 14 118 13 [1,4,9,12,7,11,0,3,0,10,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step114110 : Forces 14 118 13 [1,4,9,0,7,11,12,3,0,10,0,6,2] [] Required := by
  refine priced 8 [(1,p 0x6cd5a8a94940949c68a41842082102),(1,p 0x5ad64c94a02108),(1,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step114111 : Forces 14 118 13 [1,4,9,0,7,11,0,3,12,10,0,6,2] [] Required := by
  refine priced 9997 [(312,p 0x1b356a1ab48d5a0a94730939488c41862083102),(469,p 0x1b356a1ab48d5a0a92730939468c41862083102),(625,p 0xb5ac41ce)] ?_
  decide +kernel

theorem step114112 : Forces 14 118 13 [1,4,9,0,7,11,0,3,0,10,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step67661 : Forces 14 118 12 [1,4,9,0,7,11,0,3,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step114108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114109⟩, True.intro⟩, True.intro⟩, step114110⟩, True.intro⟩, step114111⟩, True.intro⟩, step114112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67662 : Forces 14 118 12 [1,4,9,0,7,0,11,3,0,10,0,6,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step67663 : Forces 14 118 12 [1,4,9,0,7,0,0,3,11,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step67664 : Forces 14 118 12 [1,4,9,0,7,0,0,3,0,10,11,6,2] [] Required := by
  refine priced 10 [(1,p 0xb96941544831468a41852082902),(1,p 0x99294113463142108)] ?_
  decide +kernel

theorem step35620 : Forces 14 118 11 [1,4,9,0,7,0,0,3,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step67659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67660⟩, True.intro⟩, step67661⟩, step67662⟩, True.intro⟩, step67663⟩, True.intro⟩, step67664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35621 : Forces 14 118 11 [1,4,9,0,7,0,0,3,0,0,10,6,2] [] Required := by
  refine priced 4 [(1,p 0xba64a5044d18c5162106),(1,p 0x2a99294113463142108)] ?_
  decide +kernel

theorem step18895 : Forces 14 118 10 [1,4,9,0,7,0,0,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step35615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35616⟩, True.intro⟩, step35617⟩, step35618⟩, True.intro⟩, step35619⟩, step35620⟩, step35621⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
