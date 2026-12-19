import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2679 : Forces 15 137 10 [1,3,0,0,8,0,0,0,0,0,0,6,5,2] [9] Required := by
  refine priced 58 [(4,p 0x3aeb2baa990628f34518828c2),(2,p 0x3abaeaa688e628d24418820c2),(2,p 0x2eaaa9a278c62891c318818c2)] ?_
  decide +kernel

theorem step2680 : Forces 15 137 10 [1,3,9,0,8,0,0,0,0,0,0,6,5,2] [] Required := by
  refine collision 0 3 11 14 13 ?_
  decide +kernel

theorem step2681 : Forces 15 137 10 [1,3,0,9,8,0,0,0,0,0,0,6,5,2] [] Required := by
  refine priced 20 [(1,p 0x1d75955544731439882c518828c2),(1,p 0x1d75755344731439882c518828c2),(1,p 0x5d55513cd18c50e18c4),(4,p 0x2689e318c)] ?_
  decide +kernel

theorem step2682 : Forces 15 137 10 [1,3,0,0,8,9,0,0,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x5d54d11ce71218c6)] ?_
  decide +kernel

theorem step2683 : Forces 15 137 10 [1,3,0,0,8,0,9,0,0,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d75954a41c990628f2c518828c2),(834,p 0x195554c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step6578 : Forces 15 137 11 [1,3,0,0,8,0,0,9,0,0,0,6,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d7592d282a990628f34518828c2),(2,p 0x1d5d729282688e628d24418820c2),(2,p 0x1755525282278c62891c318818c2)] ?_
  decide +kernel

theorem step6579 : Forces 15 137 11 [1,3,10,0,8,0,0,9,0,0,0,6,5,2] [] Required := by
  refine collision 1 3 11 14 13 ?_
  decide +kernel

theorem step6580 : Forces 15 137 11 [1,3,0,10,8,0,0,9,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(278,p 0xebab94941544831439882c518828c2),(833,p 0xebab94941344731431882c518828c2),(833,p 0x1525291e318c),(1667,p 0x25291e318c),(278,p 0x94a4318c),(278,p 0x4a52)] ?_
  decide +kernel

theorem step6581 : Forces 15 137 11 [1,3,0,0,8,10,0,9,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xbaa4a521ce71218c6)] ?_
  decide +kernel

theorem step6582 : Forces 15 137 11 [1,3,0,0,8,0,10,9,0,0,0,6,5,2] [] Required := by
  refine priced 10003 [(380,p 0xebac94940a49c990628f2c518828c2),(63,p 0xebab94940a49c990628f2c518828c2),(380,p 0xebab94940a49c990628d2c518828c2),(63,p 0xeaea92940949c88e628b24318818c2),(63,p 0xeaea92940949c78c628b24318818c2),(64,p 0xeaea92940949c78c628b1c318818c2),(633,p 0x6555494a078c628b1c318818c2),(379,p 0xa9294863182108)] ?_
  decide +kernel

theorem step6583 : Forces 15 137 11 [1,3,0,0,8,0,0,9,10,0,0,6,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x65529492268c628b1c318818c2),(3334,p 0x2e52943c63182108)] ?_
  decide +kernel

theorem step6584 : Forces 15 137 11 [1,3,0,0,8,0,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 9999 [(526,p 0xe9cb517292826890628d2c518828c2),(1053,p 0xd96b51525282278c628b1c318818c2),(526,p 0x18b59525282268c628b1c318818c2),(527,p 0x12948f18c61218c6),(1579,p 0x4a523c63182108)] ?_
  decide +kernel

theorem step6585 : Forces 15 137 11 [1,3,0,0,8,0,0,9,0,0,10,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x7592d2826990628f2c518828c2),(834,p 0x5d325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step2684 : Forces 15 137 10 [1,3,0,0,8,0,0,9,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step6578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6579⟩, step6580⟩, True.intro⟩, step6581⟩, step6582⟩, True.intro⟩, step6583⟩, step6584⟩, step6585⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6586 : Forces 15 137 11 [1,3,0,0,8,0,0,0,9,0,0,6,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d74c524baa990628f34518828c2),(2,p 0x1d5cb524aa688e628d24418820c2),(2,p 0x1754a5249a278c62891c318818c2)] ?_
  decide +kernel

theorem step6587 : Forces 15 137 11 [1,3,10,0,8,0,0,0,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 11 14 13 ?_
  decide +kernel

theorem step6588 : Forces 15 137 11 [1,3,0,10,8,0,0,0,9,0,0,6,5,2] [] Required := by
  refine priced 10001 [(556,p 0xeba629255544831439882c518828c2),(555,p 0xeb65a9255344731431882c518828c2),(556,p 0xa52889e318c),(1111,p 0x89e318c),(555,p 0x8420318c)] ?_
  decide +kernel

theorem step6589 : Forces 15 137 11 [1,3,0,0,8,10,0,0,9,0,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0xeba72925d528e612729134618830c2),(1,p 0xeba72925d524e612728f34618830c2),(1,p 0x6d529492688e730b1c318818c2),(2,p 0x65529492688e730b1c318818c2)] ?_
  decide +kernel

theorem step6590 : Forces 15 137 11 [1,3,0,0,8,0,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0xeba629254a41c990628f2c518828c2),(834,p 0xcaa52924c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step6591 : Forces 15 137 11 [1,3,0,0,8,0,0,10,9,0,0,6,5,2] [] Required := by
  refine priced 10000 [(83,p 0xeba729231482a992628f34618830c2),(167,p 0xeba729231482a992628f2c518828c2),(750,p 0x75529492278c628b1c318818c2),(1750,p 0x65529492268c628b1c318818c2),(1500,p 0x52943c63182108),(750,p 0x2108)] ?_
  decide +kernel

theorem step6592 : Forces 15 137 11 [1,3,0,0,8,0,0,0,9,10,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cb50e5a4aaa990628f34518828c2),(2,p 0xc5ac9a268c628b1c318818c2),(1,p 0x113c63182108),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step6593 : Forces 15 137 11 [1,3,0,0,8,0,0,0,9,0,10,6,5,2] [] Required := by
  refine priced 10002 [(192,p 0x74e524baa992628f34618830c2),(193,p 0x74e524baa990628f2c518828c2),(769,p 0x5cb524aa688e628d24418820c2),(192,p 0x5ca5249a678c628b24318818c2),(192,p 0x5ca5249a278c628b1c318818c2)] ?_
  decide +kernel

theorem step2685 : Forces 15 137 10 [1,3,0,0,8,0,0,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step6586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6587⟩, step6588⟩, True.intro⟩, step6589⟩, step6590⟩, step6591⟩, True.intro⟩, step6592⟩, step6593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2686 : Forces 15 137 10 [1,3,0,0,8,0,0,0,0,9,0,6,5,2] [] Required := by
  refine priced 9997 [(294,p 0x1d396a3abaa990628f34518828c2),(588,p 0x1d396a2eaa6890628d2c518828c2),(294,p 0x192d6a2a9a278c628b1c318818c2),(883,p 0x1344f18c61218c6),(1176,p 0x2689e318c)] ?_
  decide +kernel

theorem step2687 : Forces 15 137 10 [1,3,0,0,8,0,0,0,0,0,9,6,5,2] [] Required := by
  refine priced 58 [(4,p 0xeb2baa990628f34518828c2),(2,p 0xbaeaa688e628d24418820c2),(2,p 0xaaa9a278c62891c318818c2)] ?_
  decide +kernel

theorem step1532 : Forces 15 137 9 [1,3,0,0,8,0,0,0,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step2679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2680⟩, step2681⟩, True.intro⟩, step2682⟩, step2683⟩, step2684⟩, step2685⟩, step2686⟩, step2687⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2688 : Forces 15 137 10 [1,3,0,0,0,8,0,0,0,0,0,6,5,2] [9] Required := by
  refine priced 58 [(4,p 0x3aeb2baa49cc44f34518828c2),(2,p 0x3abaeaa641cc3cd24418820c2),(2,p 0x2eaaa9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step2689 : Forces 15 137 10 [1,3,9,0,0,8,0,0,0,0,0,6,5,2] [] Required := by
  refine collision 0 3 11 14 13 ?_
  decide +kernel

theorem step2690 : Forces 15 137 10 [1,3,0,9,0,8,0,0,0,0,0,6,5,2] [] Required := by
  refine priced 10003 [(417,p 0x1d75755320e61e314824418820c2),(416,p 0x1d5d555320e61e314824418820c2),(834,p 0x1d5d54d11ce61a314824418820c2),(2500,p 0x55344739c294a)] ?_
  decide +kernel

theorem step2691 : Forces 15 137 10 [1,3,0,0,9,8,0,0,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x5d54d11ce71218c6)] ?_
  decide +kernel

theorem step2692 : Forces 15 137 10 [1,3,0,0,0,8,9,0,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x5d54c842059218c6)] ?_
  decide +kernel

theorem step6594 : Forces 15 137 11 [1,3,0,0,0,8,0,9,0,0,0,6,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d7592d282a49cc44f34518828c2),(2,p 0x1d5d729282641cc3cd24418820c2),(2,p 0x1755525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step6595 : Forces 15 137 11 [1,3,10,0,0,8,0,9,0,0,0,6,5,2] [] Required := by
  refine collision 1 3 11 14 13 ?_
  decide +kernel

theorem step6596 : Forces 15 137 11 [1,3,0,10,0,8,0,9,0,0,0,6,5,2] [] Required := by
  refine priced 10002 [(238,p 0xebab94941320e61e314824418820c2),(476,p 0xeb2a94941320e61e314824418820c2),(238,p 0xeb2a94941120e61a314824418820c2),(477,p 0xeaea94941120e61a314824418820c2),(238,p 0xeaea92941120e61a314824418820c2),(1904,p 0xa92948739c294a),(715,p 0x94a4294a)] ?_
  decide +kernel

theorem step6597 : Forces 15 137 11 [1,3,0,0,10,8,0,9,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xbaa4a521ce71218c6)] ?_
  decide +kernel

theorem step6598 : Forces 15 137 11 [1,3,0,0,0,8,10,9,0,0,0,6,5,2] [] Required := by
  refine priced 9999 [(175,p 0xebab94940a49c4a4c44f24418820c2),(176,p 0xebaa94940949c4a4c44d24418820c2),(702,p 0xeb2a94940949c4a4c3cd24418820c2),(175,p 0x75954a4a04a4e3cd24418820c2),(877,p 0xcaa4a523491c318818c2),(1579,p 0x152529162108)] ?_
  decide +kernel

theorem step6599 : Forces 15 137 11 [1,3,0,0,0,8,0,9,10,0,0,6,5,2] [] Required := by
  refine priced 10000 [(185,p 0xeba5a9229482641cc3cd24418820c2),(926,p 0xeb2529229482641cc3cd24418820c2),(556,p 0x6d529492239cc34b1c318818c2),(555,p 0x65529492239cc3491c318818c2),(1667,p 0x294a162108)] ?_
  decide +kernel

theorem step6600 : Forces 15 137 11 [1,3,0,0,0,8,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 10003 [(1429,p 0xe9ab51529282641cc3cd24418820c2),(1428,p 0x12948739c59218c6),(1429,p 0x94a4294a)] ?_
  decide +kernel

theorem step6601 : Forces 15 137 11 [1,3,0,0,0,8,0,9,0,0,10,6,5,2] [] Required := by
  refine priced 10003 [(556,p 0x75729282641cc3cd24418820c2),(1111,p 0x5d729282641cc3cd24418820c2)] ?_
  decide +kernel

theorem step2693 : Forces 15 137 10 [1,3,0,0,0,8,0,9,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step6594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6595⟩, step6596⟩, step6597⟩, True.intro⟩, step6598⟩, True.intro⟩, step6599⟩, step6600⟩, step6601⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6602 : Forces 15 137 11 [1,3,0,0,0,8,0,0,9,0,0,6,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d74c524baa49cc44f34518828c2),(2,p 0x1d5cb524aa641cc3cd24418820c2),(2,p 0x1754a5249a239cc3491c318818c2)] ?_
  decide +kernel

theorem step6603 : Forces 15 137 11 [1,3,10,0,0,8,0,0,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 11 14 13 ?_
  decide +kernel

theorem step6604 : Forces 15 137 11 [1,3,0,10,0,8,0,0,9,0,0,6,5,2] [] Required := by
  refine priced 10002 [(278,p 0xeba72925d528e622394834618830c2),(833,p 0xeb2529255320e61e314824418820c2),(278,p 0xeae52924d11ce61a314824418820c2),(1111,p 0x529444739c294a)] ?_
  decide +kernel

theorem step6605 : Forces 15 137 11 [1,3,0,0,10,8,0,0,9,0,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0xeba72925d528e612729134618830c2),(1,p 0xeba72925d524e612728f34618830c2),(1,p 0x6d529492688e730b1c318818c2),(2,p 0x65529492688e730b1c318818c2)] ?_
  decide +kernel

theorem step6606 : Forces 15 137 11 [1,3,0,0,0,8,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 10001 [(98,p 0xeb65a9254941c420c3cd24418820c2),(196,p 0xeb25a9254941c420c3cd24418820c2),(686,p 0xeb2529254941c420c3cd24418820c2),(196,p 0xeb252924c941c420c3cd24418820c2),(197,p 0x757294926420e3cb1c318818c2),(784,p 0x1954a52442103491c318818c2),(1765,p 0x52942108162108)] ?_
  decide +kernel

theorem step6607 : Forces 15 137 11 [1,3,0,0,0,8,0,10,9,0,0,6,5,2] [] Required := by
  refine priced 10000 [(185,p 0xeba5a9229482641cc3cd24418820c2),(926,p 0xeb2529229482641cc3cd24418820c2),(556,p 0x6d529492239cc34b1c318818c2),(555,p 0x65529492239cc3491c318818c2),(1667,p 0x294a162108)] ?_
  decide +kernel

theorem step6608 : Forces 15 137 11 [1,3,0,0,0,8,0,0,9,10,0,6,5,2] [] Required := by
  refine priced 10003 [(90,p 0xe9cb50e5a4caa51cc44f34618830c2),(451,p 0xe9cb50e5a4baa51cc44f34518828c2),(270,p 0xe9cb50b5a4aa641cc3cd24418820c2),(90,p 0xc5ac99e39cc3491c318818c2),(90,p 0xc5ac89e39cc3491c318818c2),(90,p 0x2d6b2239ce3491c318818c2),(1982,p 0x44739c59218c6)] ?_
  decide +kernel

theorem step6609 : Forces 15 137 11 [1,3,0,0,0,8,0,0,9,0,10,6,5,2] [] Required := by
  refine priced 3 [(1,p 0x5ca5249a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step2694 : Forces 15 137 10 [1,3,0,0,0,8,0,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step6602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6603⟩, step6604⟩, step6605⟩, True.intro⟩, step6606⟩, step6607⟩, True.intro⟩, step6608⟩, step6609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2695 : Forces 15 137 10 [1,3,0,0,0,8,0,0,0,9,0,6,5,2] [] Required := by
  refine priced 10000 [(833,p 0x1d396a2eaa641cc3cd2c418820c2),(834,p 0x192d6a2a9a239cc34b1c318818c2),(1666,p 0x1344739c59218c6),(834,p 0x4d11ce7162108)] ?_
  decide +kernel

theorem step2696 : Forces 15 137 10 [1,3,0,0,0,8,0,0,0,0,9,6,5,2] [] Required := by
  refine priced 58 [(4,p 0xeb2baa49cc44f34518828c2),(2,p 0xbaeaa641cc3cd24418820c2),(2,p 0xaaa9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step1533 : Forces 15 137 9 [1,3,0,0,0,8,0,0,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step2688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2689⟩, step2690⟩, step2691⟩, True.intro⟩, step2692⟩, step2693⟩, step2694⟩, step2695⟩, step2696⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2697 : Forces 15 137 10 [1,3,0,0,0,0,8,0,0,0,0,6,5,2] [9] Required := by
  refine priced 58 [(4,p 0x3aeb2b94839344f34518828c2),(2,p 0x3abaea9283913cd24418820c2),(2,p 0x2eaaa990838f3491c318818c2)] ?_
  decide +kernel

theorem step2698 : Forces 15 137 10 [1,3,9,0,0,0,8,0,0,0,0,6,5,2] [] Required := by
  refine collision 0 3 11 14 13 ?_
  decide +kernel

theorem step2699 : Forces 15 137 10 [1,3,0,9,0,0,8,0,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(417,p 0x1d75954a41c9a239482c518828c2),(416,p 0x1d75754a41c99e39482c518828c2),(417,p 0x1d5d554941c89e314824418820c2),(417,p 0x154c8420318c)] ?_
  decide +kernel

theorem step2700 : Forces 15 137 10 [1,3,0,0,9,0,8,0,0,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d75954a41c990628f2c518828c2),(834,p 0x195554c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step2701 : Forces 15 137 10 [1,3,0,0,0,9,8,0,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x5d54c842059218c6)] ?_
  decide +kernel

theorem step2702 : Forces 15 137 10 [1,3,0,0,0,0,8,9,0,0,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1d65529281293913cb24418820c2),(1666,p 0x5494a46962108)] ?_
  decide +kernel

theorem step6610 : Forces 15 137 11 [1,3,0,0,0,0,8,0,9,0,0,6,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d74c524b94839344f34518828c2),(2,p 0x1d5cb524a9283913cd24418820c2),(2,p 0x1754a524990838f3491c318818c2)] ?_
  decide +kernel

theorem step6611 : Forces 15 137 11 [1,3,10,0,0,0,8,0,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 11 14 13 ?_
  decide +kernel

theorem step6612 : Forces 15 137 11 [1,3,0,10,0,0,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0xeba629254a41c9a239482c518828c2),(1,p 0xeb2529254941c89e314824418820c2),(1,p 0xa528421034529418c6)] ?_
  decide +kernel

theorem step6613 : Forces 15 137 11 [1,3,0,0,10,0,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0xeba629254a41c990628f2c518828c2),(834,p 0xcaa52924c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step6614 : Forces 15 137 11 [1,3,0,0,0,10,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xb94a50842059218c6)] ?_
  decide +kernel

theorem step6615 : Forces 15 137 11 [1,3,0,0,0,0,8,10,9,0,0,6,5,2] [] Required := by
  refine priced 10001 [(556,p 0x759294914a4113cb24418820c2),(1111,p 0x3ab94a48f34b24318818c2),(555,p 0x32a94a48f34b1c318818c2),(556,p 0x294a1a59218c6),(1666,p 0xa5286962108),(556,p 0x294a162108)] ?_
  decide +kernel

theorem step6616 : Forces 15 137 11 [1,3,0,0,0,0,8,0,9,10,0,6,5,2] [] Required := by
  refine priced 10003 [(370,p 0xe9cb50e5a4b94839544f34518828c2),(371,p 0xe9cb50e5a4b94839344f2c518828c2),(370,p 0x2d6b10840f2c91c318818c2),(1852,p 0x21081a59218c6)] ?_
  decide +kernel

theorem step6617 : Forces 15 137 11 [1,3,0,0,0,0,8,0,9,0,10,6,5,2] [] Required := by
  refine priced 50 [(1,p 0x74e524c9483954cf34618830c2),(1,p 0x74c524a94839344f2c518828c2),(1,p 0x74c524a94839344d2c518828c2),(2,p 0x64a524a9283913cd24418820c2),(1,p 0x54a524990838f34b24318818c2),(1,p 0x54a524990838f34b1c318818c2),(1,p 0x529421081a59218c6)] ?_
  decide +kernel

theorem step2703 : Forces 15 137 10 [1,3,0,0,0,0,8,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step6610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6611⟩, step6612⟩, step6613⟩, step6614⟩, True.intro⟩, step6615⟩, True.intro⟩, step6616⟩, step6617⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2704 : Forces 15 137 10 [1,3,0,0,0,0,8,0,0,9,0,6,5,2] [] Required := by
  refine priced 10004 [(781,p 0x1d396a32a94839344f2c518828c2),(157,p 0x1d396a32a94839344f2c418820c2),(624,p 0x2d6b2a890838f2c91c318818c2),(313,p 0x4c84206962108)] ?_
  decide +kernel

theorem step2705 : Forces 15 137 10 [1,3,0,0,0,0,8,0,0,0,9,6,5,2] [] Required := by
  refine priced 58 [(4,p 0xeb2b94839344f34518828c2),(2,p 0xbaea9283913cd24418820c2),(2,p 0xaaa990838f3491c318818c2)] ?_
  decide +kernel

theorem step1534 : Forces 15 137 9 [1,3,0,0,0,0,8,0,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step2697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2698⟩, step2699⟩, step2700⟩, step2701⟩, True.intro⟩, step2702⟩, step2703⟩, step2704⟩, step2705⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
