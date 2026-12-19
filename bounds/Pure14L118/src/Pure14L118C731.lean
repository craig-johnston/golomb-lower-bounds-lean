import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10436 : Forces 14 118 9 [1,4,0,0,0,0,7,6,0,0,3,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166db2d2814939344f34518828c2),(2,p 0x366b166d529281293913cd24418820c2),(2,p 0x1b358b2a992940f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step10437 : Forces 14 118 9 [1,4,8,0,0,0,7,6,0,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step19701 : Forces 14 118 10 [1,4,0,8,0,0,7,6,0,0,3,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b36d96940a49c9a2394834518828c2),(2,p 0x1b358b36a94940949c89e314824418820c2),(2,p 0x366b1655325281e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step19702 : Forces 14 118 10 [1,4,9,8,0,0,7,6,0,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step19703 : Forces 14 118 10 [1,4,0,8,9,0,7,6,0,0,3,0,2] [] Required := by
  refine priced 10003 [(526,p 0xd9ac59b6cb4a0524e4c8314398834518828c2),(527,p 0xd9ac59b5cb4a04a4e4c831439882c518828c2)] ?_
  decide +kernel

theorem step19704 : Forces 14 118 10 [1,4,0,8,0,9,7,6,0,0,3,0,2] [] Required := by
  refine priced 13 [(1,p 0xd9ac59b5ca4a04a4e25262239482c418820c2),(1,p 0xd9ac59b5c94a04a4e25261e314824418820c2)] ?_
  decide +kernel

theorem step19705 : Forces 14 118 10 [1,4,0,8,0,0,7,6,9,0,3,0,2] [] Required := by
  refine priced 16 [(1,p 0xd9ac59b354918a40b51c9a6414834518828c2),(1,p 0x366b165ca52489a294824418820c2)] ?_
  decide +kernel

theorem step19706 : Forces 14 118 10 [1,4,0,8,0,0,7,6,0,9,3,0,2] [] Required := by
  refine priced 16 [(1,p 0xd9ac58d628d96940a49c9a2394834518828c2),(1,p 0xd9ac58d628a94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step37042 : Forces 14 118 11 [1,4,0,8,0,0,7,6,0,0,3,9,2] [10] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step37043 : Forces 14 118 11 [1,4,10,8,0,0,7,6,0,0,3,9,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step37044 : Forces 14 118 11 [1,4,0,8,10,0,7,6,0,0,3,9,2] [] Required := by
  refine priced 9999 [(370,p 0x1b6cb4a0524e4c831441882c518828c2),(371,p 0x1b5cb4a04a4e4c831439882c518828c2),(370,p 0x1b5cb4a04a4e44831439882c518828c2),(370,p 0x4a52)] ?_
  decide +kernel

theorem step37045 : Forces 14 118 11 [1,4,0,8,0,10,7,6,0,0,3,9,2] [] Required := by
  refine priced 10002 [(556,p 0x1b5c94a04a4e252622394824418820c2),(555,p 0x1b5c94a04a4e25261e314824418820c2),(556,p 0xdae4a5025271e314824418820c2),(555,p 0x94a4294a)] ?_
  decide +kernel

theorem step37046 : Forces 14 118 11 [1,4,0,8,0,0,7,6,10,0,3,9,2] [] Required := by
  refine priced 9999 [(769,p 0x1b354916a40a51c9a239482c518828c2),(513,p 0x5ca52489a294824418820c2),(769,p 0x1a294a),(257,p 0x318c)] ?_
  decide +kernel

theorem step37047 : Forces 14 118 11 [1,4,0,8,0,0,7,6,0,10,3,9,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step19707 : Forces 14 118 10 [1,4,0,8,0,0,7,6,0,0,3,9,2] [] Required := by
  refine splitGap ?_ step37042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37043⟩, True.intro⟩, step37044⟩, step37045⟩, True.intro⟩, True.intro⟩, step37046⟩, step37047⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10438 : Forces 14 118 9 [1,4,0,8,0,0,7,6,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step19701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19702⟩, True.intro⟩, step19703⟩, step19704⟩, True.intro⟩, True.intro⟩, step19705⟩, step19706⟩, True.intro⟩, step19707⟩, True.intro⟩
  decide +kernel

theorem step10439 : Forces 14 118 9 [1,4,0,0,8,0,7,6,0,0,3,0,2] [] Required := by
  refine priced 10000 [(392,p 0x1b358b36d96940b49c99062912c518828c2),(147,p 0x1b358b36d96940b49c990628f2c518828c2),(196,p 0x1b358b36b94940949c890628f2c518828c2),(1030,p 0xd9ac5974c94a078c628b1c318818c2),(98,p 0x366b1655325280c630b1c318818c2)] ?_
  decide +kernel

theorem step10440 : Forces 14 118 9 [1,4,0,0,0,8,7,6,0,0,3,0,2] [] Required := by
  refine priced 100 [(1,p 0x1b358b36d9a940b49c5a4c4d344718838c2),(4,p 0x1b358b36b96940949c4a4c44f24418820c2),(1,p 0x1b358b36b96940949c4a4c44d24418820c2),(2,p 0x1b358b36a94940949c4a4c44d24418820c2),(2,p 0x1b358b36a92940949c4a4c44d24418820c2),(2,p 0xd9ac59b5494a04a4e3cd24418820c2),(6,p 0x6cd62cba64a503491c318818c2)] ?_
  decide +kernel

theorem step10441 : Forces 14 118 9 [1,4,0,0,0,0,7,6,8,0,3,0,2] [] Required := by
  refine priced 10002 [(179,p 0x1b358b366a9235481aa3954d33c618830c2),(119,p 0x1b358b366a92354816a3934d134518828c2),(178,p 0x1b358b366a922d4814a39344f34518828c2),(119,p 0x1b358b366a922d4814a39344f2c518828c2),(119,p 0x6cd62cb94a49134b24318818c2),(298,p 0x6cd62cb94a4912cb24318818c2),(119,p 0x1b358b16a50f2cb1c318818c2),(536,p 0x1b358b14a50f2cb1c318818c2)] ?_
  decide +kernel

theorem step10442 : Forces 14 118 9 [1,4,0,0,0,0,7,6,0,8,3,0,2] [] Required := by
  refine priced 10003 [(53,p 0x1b358b1ac51b352816939344f34518828c2),(53,p 0x1b358b1ac51b2d2816939344f34518828c2),(107,p 0x1b358b1ac51b2d2814939344f34518828c2),(53,p 0x1b358b1ac51b2d2814939344f2c518828c2),(53,p 0x1b358b1ac51b2d281493913cd2c518828c2),(213,p 0x1b358b1ac51729281293913cd24418820c2),(745,p 0x1b358b1ac51529281293913cd24418820c2),(53,p 0x1b358b1ac51529281293913cb24418820c2),(213,p 0x1b358b1ac51529281293913cb24318818c2)] ?_
  decide +kernel

theorem step10443 : Forces 14 118 9 [1,4,0,0,0,0,7,6,0,0,3,8,2] [] Required := by
  refine collision 6 8 10 13 13 ?_
  decide +kernel

theorem step4496 : Forces 14 118 8 [1,4,0,0,0,0,7,6,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step10436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10437⟩, step10438⟩, step10439⟩, step10440⟩, True.intro⟩, True.intro⟩, step10441⟩, step10442⟩, True.intro⟩, step10443⟩, True.intro⟩
  decide +kernel

theorem step10444 : Forces 14 118 9 [1,4,0,0,0,0,0,6,7,0,3,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166cd5245a9055344f34518828c2),(2,p 0x366b166ca52452904d13cd24418820c2),(2,p 0x6cd62c529444f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step10445 : Forces 14 118 9 [1,4,8,0,0,0,0,6,7,0,3,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step10446 : Forces 14 118 9 [1,4,0,8,0,0,0,6,7,0,3,0,2] [] Required := by
  refine priced 10000 [(388,p 0x1b358b366a9235482e9a6414834618830c2),(49,p 0x1b358b366a9235482e9a6414834518828c2),(97,p 0x1b358b366a922d482699e31482c518828c2),(194,p 0x1b358b365a922d482699e31482c418820c2),(340,p 0xd9ac5972d492689a294824418820c2),(582,p 0xd9ac58f34529418c6)] ?_
  decide +kernel

theorem step10447 : Forces 14 118 9 [1,4,0,0,8,0,0,6,7,0,3,0,2] [] Required := by
  refine priced 10005 [(135,p 0x1b358b366a9235482e992629334618830c2),(263,p 0x1b358b366a9235482e992628f34618830c2),(78,p 0x1b358b366a9235482a992628f34618830c2),(263,p 0x1b358b366a9235482a992628f34518828c2),(554,p 0x6cd62c88c63091c318818c2),(99,p 0x366b163c63182108)] ?_
  decide +kernel

theorem step19708 : Forces 14 118 10 [1,4,0,0,0,8,0,6,7,0,3,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a922d482a49cc44f34518828c2),(2,p 0x1b358b36529229482641cc3cd24418820c2),(2,p 0x366b16294a2239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step19709 : Forces 14 118 10 [1,4,9,0,0,8,0,6,7,0,3,0,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step19710 : Forces 14 118 10 [1,4,0,9,0,8,0,6,7,0,3,0,2] [] Required := by
  refine priced 25 [(1,p 0xd9ac59b35491aa41724e626414834618830c2),(1,p 0xd9ac59b2d4916a41324e61e31482c418820c2),(1,p 0x6cd62cb94a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step19711 : Forces 14 118 10 [1,4,0,0,9,8,0,6,7,0,3,0,2] [] Required := by
  refine priced 10000 [(641,p 0xd9ac59b35491aa41724e612729134618830c2),(128,p 0xd9ac58b52888e730b1c318818c2),(193,p 0xd9ac58b52888e73091c318818c2),(64,p 0xd9ac58a52888e73091c318818c2),(320,p 0x366b16294a0e73891c318818c2),(192,p 0x366b161ce71218c6)] ?_
  decide +kernel

theorem step19712 : Forces 14 118 10 [1,4,0,0,0,8,9,6,7,0,3,0,2] [] Required := by
  refine priced 10000 [(261,p 0xd9ac59b35491aa40d51c5a8c4d33c618830c2),(87,p 0x6cd62cd9aa48b520528e4cf2c418820c2),(782,p 0x366b165cb52452903cd24418820c2),(435,p 0x6cd62c52943491c318818c2)] ?_
  decide +kernel

theorem step19713 : Forces 14 118 10 [1,4,0,0,0,8,0,6,7,9,3,0,2] [] Required := by
  refine priced 58 [(4,p 0x6cd62c6b1435892a49cc44f34518828c2),(2,p 0x366b16358a2641cc3cd24418820c2),(2,p 0x1b358b2239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step19714 : Forces 14 118 10 [1,4,0,0,0,8,0,6,7,0,3,9,2] [] Required := by
  refine priced 9999 [(833,p 0x366a922d482649cc3cd2c418820c2),(834,p 0x2d4a2239cc3491c318818c2),(1666,p 0x739c59218c6),(1667,p 0x162108)] ?_
  decide +kernel

theorem step10448 : Forces 14 118 9 [1,4,0,0,0,8,0,6,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step19708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19709⟩, step19710⟩, step19711⟩, True.intro⟩, step19712⟩, True.intro⟩, True.intro⟩, step19713⟩, True.intro⟩, step19714⟩, True.intro⟩
  decide +kernel

theorem step10449 : Forces 14 118 9 [1,4,0,0,0,0,8,6,7,0,3,0,2] [] Required := by
  refine priced 10002 [(179,p 0x1b358b366a9235481aa3954d33c618830c2),(119,p 0x1b358b366a92354816a3934d134518828c2),(178,p 0x1b358b366a922d4814a39344f34518828c2),(119,p 0x1b358b366a922d4814a39344f2c518828c2),(119,p 0x6cd62cb94a49134b24318818c2),(298,p 0x6cd62cb94a4912cb24318818c2),(119,p 0x1b358b16a50f2cb1c318818c2),(536,p 0x1b358b14a50f2cb1c318818c2)] ?_
  decide +kernel

theorem step10450 : Forces 14 118 9 [1,4,0,0,0,0,0,6,7,8,3,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac58d6286b1255344f34518828c2),(2,p 0x6cd62c6b144d13cd24418820c2),(2,p 0x366b1644f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step10451 : Forces 14 118 9 [1,4,0,0,0,0,0,6,7,0,3,8,2] [] Required := by
  refine collision 7 9 10 13 13 ?_
  decide +kernel

theorem step4497 : Forces 14 118 8 [1,4,0,0,0,0,0,6,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step10444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10445⟩, step10446⟩, step10447⟩, step10448⟩, step10449⟩, True.intro⟩, True.intro⟩, step10450⟩, True.intro⟩, step10451⟩, True.intro⟩
  decide +kernel

theorem step4498 : Forces 14 118 8 [1,4,0,0,0,0,0,6,0,7,3,0,2] [] Required := by
  refine priced 7 [(1,p 0x366b16358a2e5a504d144d2c418820c2)] ?_
  decide +kernel

theorem step10452 : Forces 14 118 9 [1,4,0,0,0,0,0,6,0,0,3,7,2] [8] Required := by
  refine priced 58 [(4,p 0xdb65a5055344f34518828c2),(2,p 0xdaa52504d13cd24418820c2),(2,p 0xaa64a5044f3491c318818c2)] ?_
  decide +kernel

theorem step10453 : Forces 14 118 9 [1,4,8,0,0,0,0,6,0,0,3,7,2] [] Required := by
  refine collision 1 3 10 13 12 ?_
  decide +kernel

theorem step10454 : Forces 14 118 9 [1,4,0,8,0,0,0,6,0,0,3,7,2] [] Required := by
  refine priced 10001 [(345,p 0x6db2d28268a231482c518828c2),(345,p 0x6d725282689a314824418820c2),(344,p 0x6d725282289a294824418820c2),(518,p 0x6d325282279a294824318818c2),(172,p 0x5d325282279a294824318818c2),(2414,p 0x94a479a294a)] ?_
  decide +kernel

theorem step10455 : Forces 14 118 9 [1,4,0,0,8,0,0,6,0,0,3,7,2] [] Required := by
  refine priced 9997 [(526,p 0x6db35282a990629134518828c2),(1053,p 0x5d325282278c628b1c318818c2),(526,p 0x5d325282268c628b1c318818c2),(527,p 0x2108)] ?_
  decide +kernel

theorem step10456 : Forces 14 118 9 [1,4,0,0,0,8,0,6,0,0,3,7,2] [] Required := by
  refine priced 10000 [(667,p 0x6d729282641cc3cd24418820c2),(333,p 0x6d725282241cc34d24418820c2),(667,p 0x65325282239cc34b1c318818c2),(666,p 0x5d325282239cc3491c318818c2),(667,p 0x4a521ce7162108),(1333,p 0x2529162108)] ?_
  decide +kernel

theorem step10457 : Forces 14 118 9 [1,4,0,0,0,0,8,6,0,0,3,7,2] [] Required := by
  refine priced 4 [(1,p 0x6d3252812938f34b24318818c2),(1,p 0x94a46962108)] ?_
  decide +kernel

theorem step10458 : Forces 14 118 9 [1,4,0,0,0,0,0,6,8,0,3,7,2] [] Required := by
  refine priced 11 [(1,p 0x6cd52462904d33cd2c418820c2),(4,p 0x79a59218c6)] ?_
  decide +kernel

theorem step10459 : Forces 14 118 9 [1,4,0,0,0,0,0,6,0,8,3,7,2] [] Required := by
  refine priced 10002 [(517,p 0x365a5055344f34518828c2),(62,p 0x2e52504d144f2c518828c2),(27,p 0x2e52504d13cd2c518828c2),(418,p 0x2e52504d13cd24418820c2),(27,p 0x2e4a504cf3cd24418820c2),(10,p 0x264a5044f34d1c318818c2),(99,p 0x264a5044f34b1c318818c2),(275,p 0x264a5044f3491c318818c2),(10,p 0x264a5044d3491c318818c2),(79,p 0x1325282269a48e18c4),(10,p 0x25292269648e18c4),(179,p 0x25291e6962108)] ?_
  decide +kernel

theorem step4499 : Forces 14 118 8 [1,4,0,0,0,0,0,6,0,0,3,7,2] [] Required := by
  refine splitGap ?_ step10452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10453⟩, step10454⟩, step10455⟩, step10456⟩, step10457⟩, True.intro⟩, step10458⟩, step10459⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4500 : Forces 14 118 8 [1,4,0,0,0,0,0,0,6,0,3,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6cd62cd9aa49755344f34518828c2),(2,p 0x6cd62cd94a4954d13cd24418820c2),(2,p 0x1b358b14a51344f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step4501 : Forces 14 118 8 [1,4,7,0,0,0,0,0,6,0,3,0,2] [] Required := by
  refine priced 10004 [(707,p 0x366b166cd524baa9a278c41852082902),(217,p 0x366b165ca5249a279a58841842082102),(435,p 0xd9ac59729492689e6922106),(271,p 0xd9ac58a5289a279a2108),(163,p 0x1b358b2279a294a)] ?_
  decide +kernel

theorem step10460 : Forces 14 118 9 [1,4,0,7,0,0,0,0,6,0,3,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166cd524baa9a2394834518828c2),(2,p 0x366b166ca524aa689e314824418820c2),(2,p 0x366b16294a2689e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step10461 : Forces 14 118 9 [1,4,8,7,0,0,0,0,6,0,3,0,2] [] Required := by
  refine priced 10002 [(517,p 0x1b358b366a925d54d11ca40c51852882942),(62,p 0x1b358b365a925534511ca40a51852882942),(27,p 0x1b358b365a9255344f18a40a51852882942),(418,p 0x366b166cb524aa689e3148),(27,p 0x366b166cb5249a679e3148),(10,p 0xd9ac58c5289a279a3148),(99,p 0xd9ac58b5289a279a2948),(275,p 0x366b16294a2689e314a),(89,p 0x366b16294a2689a314a),(10,p 0x366b16294a2289a294a),(179,p 0x1b358b2279a294a)] ?_
  decide +kernel

theorem step10462 : Forces 14 118 9 [1,4,0,7,8,0,0,0,6,0,3,0,2] [] Required := by
  refine priced 5002 [(435,p 0x1b358b366a925d54c8314398834518828c2),(217,p 0x366b16294a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step19715 : Forces 14 118 10 [1,4,0,7,0,8,0,0,6,0,3,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925d524e622394834518828c2),(2,p 0x1b358b36529255320e61e314824418820c2),(2,p 0x1b358b14a513447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step19716 : Forces 14 118 10 [1,4,9,7,0,8,0,0,6,0,3,0,2] [] Required := by
  refine priced 10002 [(517,p 0xd9ac59b35492ea9273111ca40c51852882942),(62,p 0xd9ac59b2d492a99073111ca40a51852882942),(27,p 0xd9ac59b2d492a990730f18a40a51852882942),(418,p 0x1b358b365a9255320e61e3148),(27,p 0x1b358b365a924d31ce61e3148),(10,p 0x6cd62c62944d11ce61a3148),(99,p 0x6cd62c5a944d11ce61a2948),(275,p 0x1b358b14a513447398314a),(89,p 0x6cd62c52944c839c314a),(10,p 0x6cd62c529444839c294a),(179,p 0x366b1644739c294a)] ?_
  decide +kernel

theorem step19717 : Forces 14 118 10 [1,4,0,7,9,8,0,0,6,0,3,0,2] [] Required := by
  refine priced 5002 [(435,p 0xd9ac59b35492ea92730839439c834518828c2),(217,p 0xd9ac58a5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step19718 : Forces 14 118 10 [1,4,0,7,0,8,9,0,6,0,3,0,2] [] Required := by
  refine priced 10004 [(455,p 0xd9ac59b35492e520e250622394834518828c2),(454,p 0xd9ac59b2d49264a0e25061e394824418820c2),(455,p 0xd9ac5992d49264a0e25061e314824418820c2)] ?_
  decide +kernel

theorem step19719 : Forces 14 118 10 [1,4,0,7,0,8,0,9,6,0,3,0,2] [] Required := by
  refine priced 10000 [(351,p 0xd9ac59b35491aa41724e626414834618830c2),(175,p 0xd9ac59b354916a41324e62239482c518828c2),(176,p 0xd9ac59b2d4914a41324e61e314824418820c2),(526,p 0x6cd62cb96a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step19720 : Forces 14 118 10 [1,4,0,7,0,8,0,0,6,9,3,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac58d6286b125d524e622394834518828c2),(2,p 0x6cd62c6b1455320e61e314824418820c2),(2,p 0xd9ac593447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step37048 : Forces 14 118 11 [1,4,0,7,0,8,0,0,6,0,3,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step37049 : Forces 14 118 11 [1,4,10,7,0,8,0,0,6,0,3,9,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step37050 : Forces 14 118 11 [1,4,0,7,10,8,0,0,6,0,3,9,2] [] Required := by
  refine priced 10003 [(526,p 0x1b35492e992730739439c82c518828c2),(527,p 0x1b35492a992730739439c82c518828c2),(526,p 0x4c739c18c6),(1053,p 0x2239ce)] ?_
  decide +kernel

theorem step37051 : Forces 14 118 11 [1,4,0,7,0,8,10,0,6,0,3,9,2] [] Required := by
  refine priced 10002 [(357,p 0x1b35492e4a0e25062239482c518828c2),(357,p 0x1b2d49264a0e25061e39482c418820c2),(715,p 0x1b2d49264a0e25061e314824418820c2),(357,p 0x8420294a)] ?_
  decide +kernel

theorem step151864 : Forces 14 118 14 [1,4,0,7,0,8,0,10,6,0,3,9,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step151865 : Forces 14 118 14 [1,4,13,7,0,8,0,10,6,0,3,9,2] [] Required := by
  refine priced 11 [(1,p 0x365a9229482641cc3462902946),(2,p 0x16a5111ce61a2948)] ?_
  decide +kernel

theorem step151866 : Forces 14 118 14 [1,4,0,7,13,8,0,10,6,0,3,9,2] [] Required := by
  refine priced 9997 [(833,p 0xd9aa48d520992730939441c834618830c2),(834,p 0x39ce)] ?_
  decide +kernel

theorem step178126 : Forces 14 118 16 [1,4,0,7,0,8,13,10,6,0,3,9,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step178127 : Forces 14 118 16 [1,4,15,7,0,8,13,10,6,0,3,9,2] [] Required := by
  refine priced 4 [(1,p 0x172d491a3148)] ?_
  decide +kernel

theorem step178128 : Forces 14 118 16 [1,4,0,7,15,8,13,10,6,0,3,9,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step178129 : Forces 14 118 16 [1,4,0,7,0,8,13,10,6,15,3,9,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step169105 : Forces 14 118 15 [1,4,0,7,0,8,13,10,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step178126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178127⟩, True.intro⟩, step178128⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151867 : Forces 14 118 14 [1,4,0,7,0,8,13,10,6,0,3,9,2] [] Required := by
  refine advance 10 13 ?_ step169105
  decide +kernel

theorem step151868 : Forces 14 118 14 [1,4,0,7,0,8,0,10,6,13,3,9,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step116433 : Forces 14 118 13 [1,4,0,7,0,8,0,10,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step151864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151865⟩, True.intro⟩, step151866⟩, True.intro⟩, step151867⟩, True.intro⟩, True.intro⟩, step151868⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69999 : Forces 14 118 12 [1,4,0,7,0,8,0,10,6,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step116433
  decide +kernel

theorem step37052 : Forces 14 118 11 [1,4,0,7,0,8,0,10,6,0,3,9,2] [] Required := by
  refine advance 11 13 ?_ step69999
  decide +kernel

theorem step37053 : Forces 14 118 11 [1,4,0,7,0,8,0,0,6,10,3,9,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step19721 : Forces 14 118 10 [1,4,0,7,0,8,0,0,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step37048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37049⟩, True.intro⟩, step37050⟩, True.intro⟩, step37051⟩, step37052⟩, True.intro⟩, step37053⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10463 : Forces 14 118 9 [1,4,0,7,0,8,0,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step19715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19716⟩, True.intro⟩, step19717⟩, True.intro⟩, step19718⟩, step19719⟩, True.intro⟩, step19720⟩, True.intro⟩, step19721⟩, True.intro⟩
  decide +kernel

theorem step19722 : Forces 14 118 10 [1,4,0,7,0,0,8,0,6,0,3,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925ca41c9a2394834518828c2),(2,p 0x1b358b36529254941c89e314824418820c2),(2,p 0x1b358b14a51321071e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step19723 : Forces 14 118 10 [1,4,9,7,0,0,8,0,6,0,3,0,2] [] Required := by
  refine priced 10002 [(517,p 0xd9ac59b35492e520e4d11ca40c51852882942),(62,p 0xd9ac59b2d492a4a0e4511ca40a51852882942),(27,p 0xd9ac59b2d492a4a0e44f18a40a51852882942),(418,p 0x1b358b365a9254941c89e3148),(27,p 0x1b358b365a924c941c79e3148),(10,p 0x6cd62c62944c841c79a3148),(99,p 0x6cd62c5a944c841c79a2948),(275,p 0x1b358b14a51321071e314a),(89,p 0x1b358b14a51321071a314a),(10,p 0x1b358b14a51121071a294a),(179,p 0x366b1621081a294a)] ?_
  decide +kernel

theorem step19724 : Forces 14 118 10 [1,4,0,7,9,0,8,0,6,0,3,0,2] [] Required := by
  refine priced 9998 [(690,p 0xd9ac59b35492e520e4c8314398834518828c2),(344,p 0xd9ac59b2d492a4a0e4c831439882c518828c2),(345,p 0xc6304210)] ?_
  decide +kernel

theorem step19725 : Forces 14 118 10 [1,4,0,7,0,9,8,0,6,0,3,0,2] [] Required := by
  refine priced 10004 [(455,p 0xd9ac59b35492e520e250622394834518828c2),(454,p 0xd9ac59b2d49264a0e25061e394824418820c2),(455,p 0xd9ac5992d49264a0e25061e314824418820c2)] ?_
  decide +kernel

theorem step19726 : Forces 14 118 10 [1,4,0,7,0,0,8,9,6,0,3,0,2] [] Required := by
  refine priced 10001 [(667,p 0xd9ac59b354916a40a51c9a239482c518828c2),(666,p 0x366b165cb52489e314824418820c2)] ?_
  decide +kernel

theorem step19727 : Forces 14 118 10 [1,4,0,7,0,0,8,0,6,9,3,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac58d6286b125ca41c9a2394834518828c2),(2,p 0x6cd62c6b1454941c89e314824418820c2),(2,p 0xd9ac59321071e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step37054 : Forces 14 118 11 [1,4,0,7,0,0,8,0,6,0,3,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step37055 : Forces 14 118 11 [1,4,10,7,0,0,8,0,6,0,3,9,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step37056 : Forces 14 118 11 [1,4,0,7,10,0,8,0,6,0,3,9,2] [] Required := by
  refine priced 9999 [(833,p 0x1b35492e4a0e4c831439882c518828c2),(278,p 0x1b2d49264a0e44731439882c518828c2),(556,p 0x8420318c),(555,p 0x4210)] ?_
  decide +kernel

theorem step37057 : Forces 14 118 11 [1,4,0,7,0,10,8,0,6,0,3,9,2] [] Required := by
  refine priced 10002 [(357,p 0x1b35492e4a0e25062239482c518828c2),(357,p 0x1b2d49264a0e25061e39482c418820c2),(715,p 0x1b2d49264a0e25061e314824418820c2),(357,p 0x8420294a)] ?_
  decide +kernel

theorem step37058 : Forces 14 118 11 [1,4,0,7,0,0,8,10,6,0,3,9,2] [] Required := by
  refine priced 9999 [(769,p 0x1b354916a40a51c9a239482c518828c2),(513,p 0x5ca52489a294824418820c2),(769,p 0x1a294a),(257,p 0x318c)] ?_
  decide +kernel

theorem step37059 : Forces 14 118 11 [1,4,0,7,0,0,8,0,6,10,3,9,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step19728 : Forces 14 118 10 [1,4,0,7,0,0,8,0,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step37054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37055⟩, True.intro⟩, step37056⟩, step37057⟩, True.intro⟩, step37058⟩, True.intro⟩, step37059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10464 : Forces 14 118 9 [1,4,0,7,0,0,8,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step19722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19723⟩, True.intro⟩, step19724⟩, step19725⟩, True.intro⟩, step19726⟩, True.intro⟩, step19727⟩, True.intro⟩, step19728⟩, True.intro⟩
  decide +kernel

theorem step10465 : Forces 14 118 9 [1,4,0,7,0,0,0,8,6,0,3,0,2] [] Required := by
  refine priced 9998 [(685,p 0x1b358b366a922d48269a239482c518828c2),(94,p 0x1b358b3662922d482699e31482c418820c2),(62,p 0x1b358b365a9229482699e314824418820c2),(467,p 0xd9ac5972d492689a314824418820c2),(405,p 0x6cd62c79a294a)] ?_
  decide +kernel

theorem step10466 : Forces 14 118 9 [1,4,0,7,0,0,0,0,6,8,3,0,2] [] Required := by
  refine priced 58 [(4,p 0x1b358b1ac50d624baa9a2394834518828c2),(2,p 0xd9ac58d628aa689e314824418820c2),(2,p 0x1b358b2689e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step10467 : Forces 14 118 9 [1,4,0,7,0,0,0,0,6,0,3,8,2] [] Required := by
  refine priced 10 [(1,p 0x6cd524ba699e39482c518828c2),(1,p 0x44f34529418c6),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step4502 : Forces 14 118 8 [1,4,0,7,0,0,0,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step10460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10461⟩, True.intro⟩, step10462⟩, step10463⟩, step10464⟩, step10465⟩, True.intro⟩, step10466⟩, True.intro⟩, step10467⟩, True.intro⟩
  decide +kernel

theorem step4503 : Forces 14 118 8 [1,4,0,0,7,0,0,0,6,0,3,0,2] [] Required := by
  refine priced 10000 [(833,p 0x366b166cd524ba6990628f2c518828c2),(834,p 0xd9ac58b5289a278c628b1c318818c2)] ?_
  decide +kernel

end Pure14L118
