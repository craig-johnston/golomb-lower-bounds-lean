import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step36379 : Forces 14 118 11 [1,4,0,0,9,0,0,0,3,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa990628f34518828c2),(2,p 0x6ca524aa688e628d24418820c2),(2,p 0xa5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step36380 : Forces 14 118 11 [1,4,10,0,9,0,0,0,3,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step68989 : Forces 14 118 12 [1,4,0,10,9,0,0,0,3,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d54c8314398834518828c2),(2,p 0x365292553447314318824418820c2),(2,p 0x294a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step68990 : Forces 14 118 12 [1,4,11,10,9,0,0,0,3,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step115401 : Forces 14 118 13 [1,4,0,10,9,11,0,0,3,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step115402 : Forces 14 118 13 [1,4,12,10,9,11,0,0,3,0,7,6,2] [] Required := by
  refine priced 10002 [(80,p 0x1b354936a92730939439c8),(16,p 0x1b35492ea92730939439c8),(605,p 0x1b35492ea92730839439c8),(127,p 0xd98a4954c939839ca),(159,p 0xc96a4934c939839ca),(32,p 0x54a5249a639cc),(255,p 0xa5289a239cc)] ?_
  decide +kernel

theorem step168900 : Forces 14 118 15 [1,4,0,10,9,11,12,0,3,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step168901 : Forces 14 118 15 [1,4,14,10,9,11,12,0,3,0,7,6,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step183532 : Forces 14 118 17 [1,4,0,10,9,11,12,14,3,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183533 : Forces 14 118 17 [1,4,16,10,9,11,12,14,3,0,7,6,2] [] Required := by
  refine collision 2 4 6 8 26 ?_
  decide +kernel

theorem step183534 : Forces 14 118 17 [1,4,0,10,9,11,12,14,3,16,7,6,2] [] Required := by
  refine collision 6 9 9 12 29 ?_
  decide +kernel

theorem step177935 : Forces 14 118 16 [1,4,0,10,9,11,12,14,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step183532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183533⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183534⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168902 : Forces 14 118 15 [1,4,0,10,9,11,12,14,3,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step177935
  decide +kernel

theorem step168903 : Forces 14 118 15 [1,4,0,10,9,11,12,0,3,14,7,6,2] [] Required := by
  refine collision 4 7 8 13 32 ?_
  decide +kernel

theorem step151451 : Forces 14 118 14 [1,4,0,10,9,11,12,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step168900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168901⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168902⟩, True.intro⟩, step168903⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115403 : Forces 14 118 13 [1,4,0,10,9,11,12,0,3,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step151451
  decide +kernel

theorem step115404 : Forces 14 118 13 [1,4,0,10,9,11,0,12,3,0,7,6,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step115405 : Forces 14 118 13 [1,4,0,10,9,11,0,0,3,12,7,6,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step68991 : Forces 14 118 12 [1,4,0,10,9,11,0,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step115401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115402⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115403⟩, step115404⟩, True.intro⟩, step115405⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115406 : Forces 14 118 13 [1,4,0,10,9,0,11,0,3,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step115407 : Forces 14 118 13 [1,4,12,10,9,0,11,0,3,0,7,6,2] [] Required := by
  refine priced 9999 [(769,p 0x1b35492a4a0e4c73143988),(769,p 0xb94a49325071e398a),(385,p 0x2a52924c941c398c)] ?_
  decide +kernel

theorem step168904 : Forces 14 118 15 [1,4,0,10,9,12,11,0,3,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step168905 : Forces 14 118 15 [1,4,14,10,9,12,11,0,3,0,7,6,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step183535 : Forces 14 118 17 [1,4,0,10,9,12,11,14,3,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183536 : Forces 14 118 17 [1,4,16,10,9,12,11,14,3,0,7,6,2] [] Required := by
  refine collision 0 5 5 9 40 ?_
  decide +kernel

theorem step183537 : Forces 14 118 17 [1,4,0,10,9,12,11,14,3,16,7,6,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step177936 : Forces 14 118 16 [1,4,0,10,9,12,11,14,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step183535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183536⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183537⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168906 : Forces 14 118 15 [1,4,0,10,9,12,11,14,3,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step177936
  decide +kernel

theorem step168907 : Forces 14 118 15 [1,4,0,10,9,12,11,0,3,14,7,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step151452 : Forces 14 118 14 [1,4,0,10,9,12,11,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step168904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168905⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168906⟩, True.intro⟩, step168907⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115408 : Forces 14 118 13 [1,4,0,10,9,12,11,0,3,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step151452
  decide +kernel

theorem step115409 : Forces 14 118 13 [1,4,0,10,9,0,11,12,3,0,7,6,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step115410 : Forces 14 118 13 [1,4,0,10,9,0,11,0,3,12,7,6,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step68992 : Forces 14 118 12 [1,4,0,10,9,0,11,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step115406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115407⟩, True.intro⟩, True.intro⟩, step115408⟩, True.intro⟩, step115409⟩, True.intro⟩, step115410⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68993 : Forces 14 118 12 [1,4,0,10,9,0,0,11,3,0,7,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b354916a4134c831439882c518828c2),(1,p 0x3c631818c6)] ?_
  decide +kernel

theorem step68994 : Forces 14 118 12 [1,4,0,10,9,0,0,0,3,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x5d54c8314398834518828c2),(2,p 0x553447314318824418820c2),(2,p 0x2689e318a1c318818c2)] ?_
  decide +kernel

theorem step36381 : Forces 14 118 11 [1,4,0,10,9,0,0,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step68989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68990⟩, True.intro⟩, True.intro⟩, step68991⟩, step68992⟩, step68993⟩, True.intro⟩, step68994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68995 : Forces 14 118 12 [1,4,0,0,9,10,0,0,3,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step68996 : Forces 14 118 12 [1,4,11,0,9,10,0,0,3,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step115411 : Forces 14 118 13 [1,4,0,11,9,10,0,0,3,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step115412 : Forces 14 118 13 [1,4,12,11,9,10,0,0,3,0,7,6,2] [] Required := by
  refine priced 9999 [(377,p 0x1b35492ea92730939439c8),(189,p 0x1b35492ea92730839439c8),(189,p 0xd9aa4954c939839ca),(188,p 0xd98a4954c939839ca),(189,p 0x54a5249a639cc),(189,p 0xa5289a239cc)] ?_
  decide +kernel

theorem step168908 : Forces 14 118 15 [1,4,0,11,9,10,12,0,3,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step168909 : Forces 14 118 15 [1,4,14,11,9,10,12,0,3,0,7,6,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step183538 : Forces 14 118 17 [1,4,0,11,9,10,12,14,3,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183539 : Forces 14 118 17 [1,4,16,11,9,10,12,14,3,0,7,6,2] [] Required := by
  refine collision 2 5 5 8 36 ?_
  decide +kernel

theorem step183540 : Forces 14 118 17 [1,4,0,11,9,10,12,14,3,16,7,6,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step177937 : Forces 14 118 16 [1,4,0,11,9,10,12,14,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step183538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183539⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183540⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168910 : Forces 14 118 15 [1,4,0,11,9,10,12,14,3,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step177937
  decide +kernel

theorem step168911 : Forces 14 118 15 [1,4,0,11,9,10,12,0,3,14,7,6,2] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step151453 : Forces 14 118 14 [1,4,0,11,9,10,12,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step168908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168909⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168910⟩, True.intro⟩, step168911⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115413 : Forces 14 118 13 [1,4,0,11,9,10,12,0,3,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step151453
  decide +kernel

theorem step115414 : Forces 14 118 13 [1,4,0,11,9,10,0,12,3,0,7,6,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step115415 : Forces 14 118 13 [1,4,0,11,9,10,0,0,3,12,7,6,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step68997 : Forces 14 118 12 [1,4,0,11,9,10,0,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step115411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115412⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115413⟩, step115414⟩, True.intro⟩, step115415⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115416 : Forces 14 118 13 [1,4,0,0,9,10,11,0,3,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step115417 : Forces 14 118 13 [1,4,12,0,9,10,11,0,3,0,7,6,2] [] Required := by
  refine priced 11 [(1,p 0x6cd524a92838941868a41852082902),(2,p 0x14a5094202108)] ?_
  decide +kernel

theorem step115418 : Forces 14 118 13 [1,4,0,12,9,10,11,0,3,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step115419 : Forces 14 118 13 [1,4,0,0,9,10,11,12,3,0,7,6,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step115420 : Forces 14 118 13 [1,4,0,0,9,10,11,0,3,12,7,6,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step68998 : Forces 14 118 12 [1,4,0,0,9,10,11,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step115416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115417⟩, step115418⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115419⟩, True.intro⟩, step115420⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68999 : Forces 14 118 12 [1,4,0,0,9,10,0,11,3,0,7,6,2] [] Required := by
  refine priced 9997 [(714,p 0x1b35491aa41524e612728f34518828c2),(357,p 0x1529490e73891c318818c2),(1786,p 0x1ce71218c6)] ?_
  decide +kernel

theorem step69000 : Forces 14 118 12 [1,4,0,0,9,10,0,0,3,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e610728f34518828c2),(2,p 0x55320e60e728d24418820c2),(2,p 0x2688e73091c318818c2)] ?_
  decide +kernel

theorem step36382 : Forces 14 118 11 [1,4,0,0,9,10,0,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step68995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68996⟩, step68997⟩, True.intro⟩, True.intro⟩, step68998⟩, step68999⟩, True.intro⟩, step69000⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69001 : Forces 14 118 12 [1,4,0,0,9,0,10,0,3,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step69002 : Forces 14 118 12 [1,4,11,0,9,0,10,0,3,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step115421 : Forces 14 118 13 [1,4,0,11,9,0,10,0,3,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step115422 : Forces 14 118 13 [1,4,12,11,9,0,10,0,3,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e4c73143188),(1,p 0x9420318c)] ?_
  decide +kernel

theorem step168912 : Forces 14 118 15 [1,4,0,11,9,12,10,0,3,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step168913 : Forces 14 118 15 [1,4,14,11,9,12,10,0,3,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c),(2,p 0x4210)] ?_
  decide +kernel

theorem step183541 : Forces 14 118 17 [1,4,0,11,9,12,10,14,3,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183542 : Forces 14 118 17 [1,4,16,11,9,12,10,14,3,0,7,6,2] [] Required := by
  refine collision 2 4 6 9 27 ?_
  decide +kernel

theorem step183543 : Forces 14 118 17 [1,4,0,11,9,12,10,14,3,16,7,6,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step177938 : Forces 14 118 16 [1,4,0,11,9,12,10,14,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step183541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183542⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183543⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168914 : Forces 14 118 15 [1,4,0,11,9,12,10,14,3,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step177938
  decide +kernel

theorem step168915 : Forces 14 118 15 [1,4,0,11,9,12,10,0,3,14,7,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step151454 : Forces 14 118 14 [1,4,0,11,9,12,10,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step168912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168914⟩, True.intro⟩, step168915⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115423 : Forces 14 118 13 [1,4,0,11,9,12,10,0,3,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step151454
  decide +kernel

theorem step115424 : Forces 14 118 13 [1,4,0,11,9,0,10,12,3,0,7,6,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step115425 : Forces 14 118 13 [1,4,0,11,9,0,10,0,3,12,7,6,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step69003 : Forces 14 118 12 [1,4,0,11,9,0,10,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step115421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115422⟩, True.intro⟩, True.intro⟩, step115423⟩, True.intro⟩, step115424⟩, True.intro⟩, step115425⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115426 : Forces 14 118 13 [1,4,0,0,9,11,10,0,3,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step115427 : Forces 14 118 13 [1,4,12,0,9,11,10,0,3,0,7,6,2] [] Required := by
  refine priced 11 [(1,p 0x6cd524a92838941868a41852082902),(2,p 0x14a5094202108)] ?_
  decide +kernel

theorem step115428 : Forces 14 118 13 [1,4,0,12,9,11,10,0,3,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step115429 : Forces 14 118 13 [1,4,0,0,9,11,10,12,3,0,7,6,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step115430 : Forces 14 118 13 [1,4,0,0,9,11,10,0,3,12,7,6,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step69004 : Forces 14 118 12 [1,4,0,0,9,11,10,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step115426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115427⟩, step115428⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115429⟩, True.intro⟩, step115430⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69005 : Forces 14 118 12 [1,4,0,0,9,0,10,11,3,0,7,6,2] [] Required := by
  refine priced 9997 [(714,p 0x1b35491aa40b51c992628f34518828c2),(357,p 0xc63091c318818c2),(1786,p 0x18c61218c6)] ?_
  decide +kernel

theorem step69006 : Forces 14 118 12 [1,4,0,0,9,0,10,0,3,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step36383 : Forces 14 118 11 [1,4,0,0,9,0,10,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step69001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69002⟩, step69003⟩, True.intro⟩, step69004⟩, True.intro⟩, step69005⟩, True.intro⟩, step69006⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36384 : Forces 14 118 11 [1,4,0,0,9,0,0,10,3,0,7,6,2] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step36385 : Forces 14 118 11 [1,4,0,0,9,0,0,0,3,10,7,6,2] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step19266 : Forces 14 118 10 [1,4,0,0,9,0,0,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step36379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36380⟩, step36381⟩, True.intro⟩, step36382⟩, step36383⟩, step36384⟩, True.intro⟩, step36385⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36386 : Forces 14 118 11 [1,4,0,0,0,9,0,0,3,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step36387 : Forces 14 118 11 [1,4,10,0,0,9,0,0,3,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step69007 : Forces 14 118 12 [1,4,0,10,0,9,0,0,3,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step69008 : Forces 14 118 12 [1,4,11,10,0,9,0,0,3,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step115431 : Forces 14 118 13 [1,4,0,10,11,9,0,0,3,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step115432 : Forces 14 118 13 [1,4,12,10,11,9,0,0,3,0,7,6,2] [] Required := by
  refine priced 9999 [(377,p 0x1b35492ea92730939439c8),(189,p 0x1b35492ea92730839439c8),(189,p 0xd9aa4954c939839ca),(188,p 0xd98a4954c939839ca),(189,p 0x54a5249a639cc),(189,p 0xa5289a239cc)] ?_
  decide +kernel

theorem step115433 : Forces 14 118 13 [1,4,0,10,11,9,12,0,3,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step115434 : Forces 14 118 13 [1,4,0,10,11,9,0,12,3,0,7,6,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step115435 : Forces 14 118 13 [1,4,0,10,11,9,0,0,3,12,7,6,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step69009 : Forces 14 118 12 [1,4,0,10,11,9,0,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step115431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115432⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115433⟩, step115434⟩, True.intro⟩, step115435⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115436 : Forces 14 118 13 [1,4,0,10,0,9,11,0,3,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step115437 : Forces 14 118 13 [1,4,12,10,0,9,11,0,3,0,7,6,2] [] Required := by
  refine priced 10000 [(588,p 0xd9aa495250712830f1ca40c51852882942),(1177,p 0xb96a49325071a2948),(588,p 0x9420294a)] ?_
  decide +kernel

theorem step168916 : Forces 14 118 15 [1,4,0,10,12,9,11,0,3,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step168917 : Forces 14 118 15 [1,4,14,10,12,9,11,0,3,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c),(2,p 0x4210)] ?_
  decide +kernel

theorem step183544 : Forces 14 118 17 [1,4,0,10,12,9,11,14,3,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183545 : Forces 14 118 17 [1,4,16,10,12,9,11,14,3,0,7,6,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step183546 : Forces 14 118 17 [1,4,0,10,12,9,11,14,3,16,7,6,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step177939 : Forces 14 118 16 [1,4,0,10,12,9,11,14,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step183544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183546⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168918 : Forces 14 118 15 [1,4,0,10,12,9,11,14,3,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step177939
  decide +kernel

theorem step168919 : Forces 14 118 15 [1,4,0,10,12,9,11,0,3,14,7,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step151455 : Forces 14 118 14 [1,4,0,10,12,9,11,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step168916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168918⟩, True.intro⟩, step168919⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115438 : Forces 14 118 13 [1,4,0,10,12,9,11,0,3,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step151455
  decide +kernel

theorem step115439 : Forces 14 118 13 [1,4,0,10,0,9,11,12,3,0,7,6,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step115440 : Forces 14 118 13 [1,4,0,10,0,9,11,0,3,12,7,6,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step69010 : Forces 14 118 12 [1,4,0,10,0,9,11,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step115436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115437⟩, True.intro⟩, step115438⟩, True.intro⟩, True.intro⟩, step115439⟩, True.intro⟩, step115440⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69011 : Forces 14 118 12 [1,4,0,10,0,9,0,11,3,0,7,6,2] [] Required := by
  refine priced 10000 [(333,p 0x1b354916a41324e61e394834518828c2),(667,p 0x1b354916a41324e61e31482c418820c2),(2000,p 0xe738529418c6),(667,p 0x739c294a)] ?_
  decide +kernel

theorem step69012 : Forces 14 118 12 [1,4,0,10,0,9,0,0,3,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step36388 : Forces 14 118 11 [1,4,0,10,0,9,0,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step69007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69008⟩, True.intro⟩, step69009⟩, True.intro⟩, step69010⟩, step69011⟩, True.intro⟩, step69012⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69013 : Forces 14 118 12 [1,4,0,0,10,9,0,0,3,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step69014 : Forces 14 118 12 [1,4,11,0,10,9,0,0,3,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step115441 : Forces 14 118 13 [1,4,0,11,10,9,0,0,3,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step115442 : Forces 14 118 13 [1,4,12,11,10,9,0,0,3,0,7,6,2] [] Required := by
  refine priced 9999 [(377,p 0x1b35492ea92730939439c8),(189,p 0x1b35492ea92730839439c8),(189,p 0xd9aa4954c939839ca),(188,p 0xd98a4954c939839ca),(189,p 0x54a5249a639cc),(189,p 0xa5289a239cc)] ?_
  decide +kernel

theorem step115443 : Forces 14 118 13 [1,4,0,11,10,9,12,0,3,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step115444 : Forces 14 118 13 [1,4,0,11,10,9,0,12,3,0,7,6,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step115445 : Forces 14 118 13 [1,4,0,11,10,9,0,0,3,12,7,6,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step69015 : Forces 14 118 12 [1,4,0,11,10,9,0,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step115441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115442⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115443⟩, step115444⟩, True.intro⟩, step115445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115446 : Forces 14 118 13 [1,4,0,0,10,9,11,0,3,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step115447 : Forces 14 118 13 [1,4,12,0,10,9,11,0,3,0,7,6,2] [] Required := by
  refine priced 11 [(1,p 0x6cd524a92838941868a41852082902),(2,p 0x14a5094202108)] ?_
  decide +kernel

theorem step168920 : Forces 14 118 15 [1,4,0,12,10,9,11,0,3,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step168921 : Forces 14 118 15 [1,4,14,12,10,9,11,0,3,0,7,6,2] [] Required := by
  refine collision 1 4 4 7 30 ?_
  decide +kernel

theorem step183547 : Forces 14 118 17 [1,4,0,12,10,9,11,14,3,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183548 : Forces 14 118 17 [1,4,16,12,10,9,11,14,3,0,7,6,2] [] Required := by
  refine collision 2 4 6 9 28 ?_
  decide +kernel

theorem step183549 : Forces 14 118 17 [1,4,0,12,10,9,11,14,3,16,7,6,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step177940 : Forces 14 118 16 [1,4,0,12,10,9,11,14,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step183547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183548⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183549⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168922 : Forces 14 118 15 [1,4,0,12,10,9,11,14,3,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step177940
  decide +kernel

theorem step168923 : Forces 14 118 15 [1,4,0,12,10,9,11,0,3,14,7,6,2] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step151456 : Forces 14 118 14 [1,4,0,12,10,9,11,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step168920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168921⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168922⟩, True.intro⟩, step168923⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115448 : Forces 14 118 13 [1,4,0,12,10,9,11,0,3,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step151456
  decide +kernel

theorem step115449 : Forces 14 118 13 [1,4,0,0,10,9,11,12,3,0,7,6,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step115450 : Forces 14 118 13 [1,4,0,0,10,9,11,0,3,12,7,6,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step69016 : Forces 14 118 12 [1,4,0,0,10,9,11,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step115446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115447⟩, step115448⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115449⟩, True.intro⟩, step115450⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69017 : Forces 14 118 12 [1,4,0,0,10,9,0,11,3,0,7,6,2] [] Required := by
  refine priced 9997 [(714,p 0x1b35491aa41524e612728f34518828c2),(357,p 0x1529490e73891c318818c2),(1786,p 0x1ce71218c6)] ?_
  decide +kernel

theorem step69018 : Forces 14 118 12 [1,4,0,0,10,9,0,0,3,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e610728f34518828c2),(2,p 0x55320e60e728d24418820c2),(2,p 0x2688e73091c318818c2)] ?_
  decide +kernel

theorem step36389 : Forces 14 118 11 [1,4,0,0,10,9,0,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step69013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69014⟩, step69015⟩, True.intro⟩, True.intro⟩, step69016⟩, step69017⟩, True.intro⟩, step69018⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69019 : Forces 14 118 12 [1,4,0,0,0,9,10,0,3,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step69020 : Forces 14 118 12 [1,4,11,0,0,9,10,0,3,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step115451 : Forces 14 118 13 [1,4,0,11,0,9,10,0,3,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step115452 : Forces 14 118 13 [1,4,12,11,0,9,10,0,3,0,7,6,2] [] Required := by
  refine priced 10000 [(588,p 0xd9aa495250712830f1ca40c51852882942),(1177,p 0xb96a49325071a2948),(588,p 0x9420294a)] ?_
  decide +kernel

theorem step168924 : Forces 14 118 15 [1,4,0,11,12,9,10,0,3,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step168925 : Forces 14 118 15 [1,4,14,11,12,9,10,0,3,0,7,6,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step183550 : Forces 14 118 17 [1,4,0,11,12,9,10,14,3,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183551 : Forces 14 118 17 [1,4,16,11,12,9,10,14,3,0,7,6,2] [] Required := by
  refine collision 2 4 6 9 27 ?_
  decide +kernel

theorem step183552 : Forces 14 118 17 [1,4,0,11,12,9,10,14,3,16,7,6,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step177941 : Forces 14 118 16 [1,4,0,11,12,9,10,14,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step183550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183551⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183552⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168926 : Forces 14 118 15 [1,4,0,11,12,9,10,14,3,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step177941
  decide +kernel

theorem step168927 : Forces 14 118 15 [1,4,0,11,12,9,10,0,3,14,7,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step151457 : Forces 14 118 14 [1,4,0,11,12,9,10,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step168924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168926⟩, True.intro⟩, step168927⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115453 : Forces 14 118 13 [1,4,0,11,12,9,10,0,3,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step151457
  decide +kernel

theorem step115454 : Forces 14 118 13 [1,4,0,11,0,9,10,12,3,0,7,6,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step115455 : Forces 14 118 13 [1,4,0,11,0,9,10,0,3,12,7,6,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step69021 : Forces 14 118 12 [1,4,0,11,0,9,10,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step115451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115452⟩, True.intro⟩, step115453⟩, True.intro⟩, True.intro⟩, step115454⟩, True.intro⟩, step115455⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115456 : Forces 14 118 13 [1,4,0,0,11,9,10,0,3,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step115457 : Forces 14 118 13 [1,4,12,0,11,9,10,0,3,0,7,6,2] [] Required := by
  refine priced 11 [(1,p 0x6cd524a92838941868a41852082902),(2,p 0x14a5094202108)] ?_
  decide +kernel

theorem step168928 : Forces 14 118 15 [1,4,0,12,11,9,10,0,3,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step168929 : Forces 14 118 15 [1,4,14,12,11,9,10,0,3,0,7,6,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step183553 : Forces 14 118 17 [1,4,0,12,11,9,10,14,3,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183554 : Forces 14 118 17 [1,4,16,12,11,9,10,14,3,0,7,6,2] [] Required := by
  refine collision 0 4 5 8 33 ?_
  decide +kernel

theorem step183555 : Forces 14 118 17 [1,4,0,12,11,9,10,14,3,16,7,6,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step177942 : Forces 14 118 16 [1,4,0,12,11,9,10,14,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step183553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183555⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168930 : Forces 14 118 15 [1,4,0,12,11,9,10,14,3,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step177942
  decide +kernel

theorem step168931 : Forces 14 118 15 [1,4,0,12,11,9,10,0,3,14,7,6,2] [] Required := by
  refine collision 3 6 8 13 32 ?_
  decide +kernel

theorem step151458 : Forces 14 118 14 [1,4,0,12,11,9,10,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step168928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168929⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168930⟩, True.intro⟩, step168931⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115458 : Forces 14 118 13 [1,4,0,12,11,9,10,0,3,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step151458
  decide +kernel

theorem step115459 : Forces 14 118 13 [1,4,0,0,11,9,10,12,3,0,7,6,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step115460 : Forces 14 118 13 [1,4,0,0,11,9,10,0,3,12,7,6,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step69022 : Forces 14 118 12 [1,4,0,0,11,9,10,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step115456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115457⟩, step115458⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115459⟩, True.intro⟩, step115460⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69023 : Forces 14 118 12 [1,4,0,0,0,9,10,11,3,0,7,6,2] [] Required := by
  refine priced 10004 [(556,p 0xd9aa48b520528e3cd24418820c2),(555,p 0x2a52923491c318818c2),(1111,p 0x2a52922c91c318818c2),(556,p 0x52942c91c318818c2),(4444,p 0x162108)] ?_
  decide +kernel

theorem step69024 : Forces 14 118 12 [1,4,0,0,0,9,10,0,3,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step36390 : Forces 14 118 11 [1,4,0,0,0,9,10,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step69019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69020⟩, step69021⟩, step69022⟩, True.intro⟩, True.intro⟩, step69023⟩, True.intro⟩, step69024⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36391 : Forces 14 118 11 [1,4,0,0,0,9,0,10,3,0,7,6,2] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step36392 : Forces 14 118 11 [1,4,0,0,0,9,0,0,3,10,7,6,2] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step19267 : Forces 14 118 10 [1,4,0,0,0,9,0,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step36386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36387⟩, step36388⟩, step36389⟩, True.intro⟩, step36390⟩, step36391⟩, True.intro⟩, step36392⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36393 : Forces 14 118 11 [1,4,0,0,0,0,9,0,3,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step36394 : Forces 14 118 11 [1,4,10,0,0,0,9,0,3,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step69025 : Forces 14 118 12 [1,4,0,10,0,0,9,0,3,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step69026 : Forces 14 118 12 [1,4,11,10,0,0,9,0,3,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step115461 : Forces 14 118 13 [1,4,0,10,11,0,9,0,3,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step115462 : Forces 14 118 13 [1,4,12,10,11,0,9,0,3,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e4c73143188),(1,p 0x9420318c)] ?_
  decide +kernel

theorem step115463 : Forces 14 118 13 [1,4,0,10,11,12,9,0,3,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step115464 : Forces 14 118 13 [1,4,0,10,11,0,9,12,3,0,7,6,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step115465 : Forces 14 118 13 [1,4,0,10,11,0,9,0,3,12,7,6,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step69027 : Forces 14 118 12 [1,4,0,10,11,0,9,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step115461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115462⟩, True.intro⟩, True.intro⟩, step115463⟩, True.intro⟩, step115464⟩, True.intro⟩, step115465⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115466 : Forces 14 118 13 [1,4,0,10,0,11,9,0,3,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step115467 : Forces 14 118 13 [1,4,12,10,0,11,9,0,3,0,7,6,2] [] Required := by
  refine priced 10000 [(588,p 0xd9aa495250712830f1ca40c51852882942),(1177,p 0xb96a49325071a2948),(588,p 0x9420294a)] ?_
  decide +kernel

theorem step168932 : Forces 14 118 15 [1,4,0,10,12,11,9,0,3,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step168933 : Forces 14 118 15 [1,4,14,10,12,11,9,0,3,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c),(2,p 0x4210)] ?_
  decide +kernel

theorem step168934 : Forces 14 118 15 [1,4,0,10,12,11,9,14,3,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step168935 : Forces 14 118 15 [1,4,0,10,12,11,9,0,3,14,7,6,2] [] Required := by
  refine collision 4 7 8 13 32 ?_
  decide +kernel

theorem step151459 : Forces 14 118 14 [1,4,0,10,12,11,9,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step168932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168934⟩, True.intro⟩, step168935⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115468 : Forces 14 118 13 [1,4,0,10,12,11,9,0,3,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step151459
  decide +kernel

theorem step115469 : Forces 14 118 13 [1,4,0,10,0,11,9,12,3,0,7,6,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step115470 : Forces 14 118 13 [1,4,0,10,0,11,9,0,3,12,7,6,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step69028 : Forces 14 118 12 [1,4,0,10,0,11,9,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step115466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115467⟩, True.intro⟩, step115468⟩, True.intro⟩, True.intro⟩, step115469⟩, True.intro⟩, step115470⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69029 : Forces 14 118 12 [1,4,0,10,0,0,9,11,3,0,7,6,2] [] Required := by
  refine priced 40 [(2,p 0x1b35491aa40b51c9a639482c518828c2),(1,p 0xd9aa48b52099e31482c418820c2),(1,p 0x1529491e294a24318818c2),(11,p 0x34529418c6)] ?_
  decide +kernel

theorem step69030 : Forces 14 118 12 [1,4,0,10,0,0,9,0,3,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step36395 : Forces 14 118 11 [1,4,0,10,0,0,9,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step69025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69026⟩, True.intro⟩, step69027⟩, step69028⟩, True.intro⟩, step69029⟩, True.intro⟩, step69030⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69031 : Forces 14 118 12 [1,4,0,0,10,0,9,0,3,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step69032 : Forces 14 118 12 [1,4,11,0,10,0,9,0,3,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step115471 : Forces 14 118 13 [1,4,0,11,10,0,9,0,3,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step115472 : Forces 14 118 13 [1,4,12,11,10,0,9,0,3,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e4c73143188),(1,p 0x9420318c)] ?_
  decide +kernel

theorem step115473 : Forces 14 118 13 [1,4,0,11,10,12,9,0,3,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step115474 : Forces 14 118 13 [1,4,0,11,10,0,9,12,3,0,7,6,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step115475 : Forces 14 118 13 [1,4,0,11,10,0,9,0,3,12,7,6,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step69033 : Forces 14 118 12 [1,4,0,11,10,0,9,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step115471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115472⟩, True.intro⟩, True.intro⟩, step115473⟩, True.intro⟩, step115474⟩, True.intro⟩, step115475⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115476 : Forces 14 118 13 [1,4,0,0,10,11,9,0,3,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step115477 : Forces 14 118 13 [1,4,12,0,10,11,9,0,3,0,7,6,2] [] Required := by
  refine priced 11 [(1,p 0x6cd524a92838941868a41852082902),(2,p 0x14a5094202108)] ?_
  decide +kernel

theorem step168936 : Forces 14 118 15 [1,4,0,12,10,11,9,0,3,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step168937 : Forces 14 118 15 [1,4,14,12,10,11,9,0,3,0,7,6,2] [] Required := by
  refine collision 1 4 4 7 30 ?_
  decide +kernel

theorem step183556 : Forces 14 118 17 [1,4,0,12,10,11,9,14,3,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183557 : Forces 14 118 17 [1,4,16,12,10,11,9,14,3,0,7,6,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step183558 : Forces 14 118 17 [1,4,0,12,10,11,9,14,3,16,7,6,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step177943 : Forces 14 118 16 [1,4,0,12,10,11,9,14,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step183556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183558⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168938 : Forces 14 118 15 [1,4,0,12,10,11,9,14,3,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step177943
  decide +kernel

theorem step168939 : Forces 14 118 15 [1,4,0,12,10,11,9,0,3,14,7,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step151460 : Forces 14 118 14 [1,4,0,12,10,11,9,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step168936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168937⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168938⟩, True.intro⟩, step168939⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115478 : Forces 14 118 13 [1,4,0,12,10,11,9,0,3,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step151460
  decide +kernel

theorem step115479 : Forces 14 118 13 [1,4,0,0,10,11,9,12,3,0,7,6,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step115480 : Forces 14 118 13 [1,4,0,0,10,11,9,0,3,12,7,6,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step69034 : Forces 14 118 12 [1,4,0,0,10,11,9,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step115476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115477⟩, step115478⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115479⟩, True.intro⟩, step115480⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69035 : Forces 14 118 12 [1,4,0,0,10,0,9,11,3,0,7,6,2] [] Required := by
  refine priced 9997 [(714,p 0x1b35491aa40b51c992628f34518828c2),(357,p 0xc63091c318818c2),(1786,p 0x18c61218c6)] ?_
  decide +kernel

theorem step69036 : Forces 14 118 12 [1,4,0,0,10,0,9,0,3,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step36396 : Forces 14 118 11 [1,4,0,0,10,0,9,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step69031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69032⟩, step69033⟩, True.intro⟩, step69034⟩, True.intro⟩, step69035⟩, True.intro⟩, step69036⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69037 : Forces 14 118 12 [1,4,0,0,0,10,9,0,3,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step69038 : Forces 14 118 12 [1,4,11,0,0,10,9,0,3,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step115481 : Forces 14 118 13 [1,4,0,11,0,10,9,0,3,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step115482 : Forces 14 118 13 [1,4,12,11,0,10,9,0,3,0,7,6,2] [] Required := by
  refine priced 10000 [(588,p 0xd9aa495250712830f1ca40c51852882942),(1177,p 0xb96a49325071a2948),(588,p 0x9420294a)] ?_
  decide +kernel

theorem step168940 : Forces 14 118 15 [1,4,0,11,12,10,9,0,3,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step168941 : Forces 14 118 15 [1,4,14,11,12,10,9,0,3,0,7,6,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step168942 : Forces 14 118 15 [1,4,0,11,12,10,9,14,3,0,7,6,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step168943 : Forces 14 118 15 [1,4,0,11,12,10,9,0,3,14,7,6,2] [] Required := by
  refine priced 58 [(4,p 0xb948389418420a34518828c2),(2,p 0x54941c420c24418820c2),(2,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step151461 : Forces 14 118 14 [1,4,0,11,12,10,9,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step168940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168942⟩, True.intro⟩, step168943⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115483 : Forces 14 118 13 [1,4,0,11,12,10,9,0,3,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step151461
  decide +kernel

theorem step115484 : Forces 14 118 13 [1,4,0,11,0,10,9,12,3,0,7,6,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step115485 : Forces 14 118 13 [1,4,0,11,0,10,9,0,3,12,7,6,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step69039 : Forces 14 118 12 [1,4,0,11,0,10,9,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step115481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115482⟩, True.intro⟩, step115483⟩, True.intro⟩, True.intro⟩, step115484⟩, True.intro⟩, step115485⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115486 : Forces 14 118 13 [1,4,0,0,11,10,9,0,3,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step115487 : Forces 14 118 13 [1,4,12,0,11,10,9,0,3,0,7,6,2] [] Required := by
  refine priced 11 [(1,p 0x6cd524a92838941868a41852082902),(2,p 0x14a5094202108)] ?_
  decide +kernel

theorem step168944 : Forces 14 118 15 [1,4,0,12,11,10,9,0,3,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step168945 : Forces 14 118 15 [1,4,14,12,11,10,9,0,3,0,7,6,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step168946 : Forces 14 118 15 [1,4,0,12,11,10,9,14,3,0,7,6,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step168947 : Forces 14 118 15 [1,4,0,12,11,10,9,0,3,14,7,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step151462 : Forces 14 118 14 [1,4,0,12,11,10,9,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step168944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168945⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168946⟩, True.intro⟩, step168947⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115488 : Forces 14 118 13 [1,4,0,12,11,10,9,0,3,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step151462
  decide +kernel

theorem step115489 : Forces 14 118 13 [1,4,0,0,11,10,9,12,3,0,7,6,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step115490 : Forces 14 118 13 [1,4,0,0,11,10,9,0,3,12,7,6,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step69040 : Forces 14 118 12 [1,4,0,0,11,10,9,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step115486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115487⟩, step115488⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115489⟩, True.intro⟩, step115490⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69041 : Forces 14 118 12 [1,4,0,0,0,10,9,11,3,0,7,6,2] [] Required := by
  refine priced 10004 [(556,p 0xd9aa48b520528e3cd24418820c2),(555,p 0x2a52923491c318818c2),(1111,p 0x2a52922c91c318818c2),(556,p 0x52942c91c318818c2),(4444,p 0x162108)] ?_
  decide +kernel

theorem step69042 : Forces 14 118 12 [1,4,0,0,0,10,9,0,3,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step36397 : Forces 14 118 11 [1,4,0,0,0,10,9,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step69037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69038⟩, step69039⟩, step69040⟩, True.intro⟩, True.intro⟩, step69041⟩, True.intro⟩, step69042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36398 : Forces 14 118 11 [1,4,0,0,0,0,9,10,3,0,7,6,2] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step36399 : Forces 14 118 11 [1,4,0,0,0,0,9,0,3,10,7,6,2] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step19268 : Forces 14 118 10 [1,4,0,0,0,0,9,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step36393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36394⟩, step36395⟩, step36396⟩, step36397⟩, True.intro⟩, step36398⟩, True.intro⟩, step36399⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19269 : Forces 14 118 10 [1,4,0,0,0,0,0,9,3,0,7,6,2] [] Required := by
  refine priced 9999 [(714,p 0x6cd5246a905534cf34518828c2),(715,p 0x529444d2c91c318818c2),(714,p 0x79a59218c6),(714,p 0x63182108)] ?_
  decide +kernel

theorem step19270 : Forces 14 118 10 [1,4,0,0,0,0,0,0,3,9,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x1755344f34518828c2),(2,p 0x154d13cd24418820c2),(2,p 0x1344f3491c318818c2)] ?_
  decide +kernel

theorem step393 : Forces 14 118 5 [1,0,4,0,0,0,0,0,3,0,0,0,2] [] Required := by
  refine priced 10000 [(833,p 0xdb6d9aa49555344d1883162882),(834,p 0xdb6a94a49344f34910830e1882)] ?_
  decide +kernel

end Pure14L118
