import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22190 : Forces 14 118 10 [3,1,0,0,0,0,5,0,7,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524b94839344f34518828c2),(2,p 0x1b6ca524a9283913cd24418820c2),(2,p 0x6ca528990838f3491c318818c2)] ?_
  decide +kernel

theorem step22191 : Forces 14 118 10 [3,1,9,0,0,0,5,0,7,0,0,6,2] [] Required := by
  refine priced 10001 [(761,p 0xdb66a9254a41c9a278a41852082902),(326,p 0xdae52924c941c89e58841842082102),(109,p 0xdaa52924c841c7962108),(434,p 0xdaa529244841c7962108),(109,p 0xbaa529244841c7962108),(109,p 0xb94a5084207962108)] ?_
  decide +kernel

theorem step22192 : Forces 14 118 10 [3,1,0,9,0,0,5,0,7,0,0,6,2] [] Required := by
  refine priced 5001 [(397,p 0xdb66a9254a41c9a239482c518828c2),(79,p 0xdb65a9254941c99e314824418820c2),(119,p 0xdae52924c941c99e294824418820c2),(40,p 0xdae52924c941c79e294824418820c2)] ?_
  decide +kernel

theorem step22193 : Forces 14 118 10 [3,1,0,0,9,0,5,0,7,0,0,6,2] [] Required := by
  refine priced 9999 [(952,p 0xdb66a9254a41c990628f2c518828c2),(477,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step41491 : Forces 14 118 11 [3,1,0,0,0,9,5,0,7,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step41492 : Forces 14 118 11 [3,1,10,0,0,9,5,0,7,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step41493 : Forces 14 118 11 [3,1,0,10,0,9,5,0,7,0,0,6,2] [] Required := by
  refine priced 10000 [(667,p 0x6db35492a520e25062239482c518828c2),(333,p 0x6db2d492a4a0e25061e394824418820c2),(333,p 0x6d72949264a0e21061e294824418820c2)] ?_
  decide +kernel

theorem step41494 : Forces 14 118 11 [3,1,0,0,10,9,5,0,7,0,0,6,2] [] Required := by
  refine priced 9999 [(952,p 0x6db35492a520e250610828f2c518828c2),(477,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step41495 : Forces 14 118 11 [3,1,0,0,0,9,5,10,7,0,0,6,2] [] Required := by
  refine priced 9999 [(148,p 0x6db354916a40a51c528c4cf34618830c2),(74,p 0x36d96a48a520528e44f24418820c2),(148,p 0x1b6cb524529044f24418820c2),(74,p 0x1b6cb524529044d24418820c2),(889,p 0x1b6ca52452903cd24418820c2),(371,p 0xdaa52923cb1c318818c2)] ?_
  decide +kernel

theorem step41496 : Forces 14 118 11 [3,1,0,0,0,9,5,0,7,10,0,6,2] [] Required := by
  refine priced 10001 [(189,p 0x6cd5a86ad254a41c520c44f34618828c2),(566,p 0x6cd5a86ad254a41c4a0c44f2c518820c2),(377,p 0x6cd5a85ad254941c4a0c3cd24418820c2),(189,p 0xc5ac42103491c318818c2),(188,p 0xb5ac42103491c318818c2)] ?_
  decide +kernel

theorem step79627 : Forces 14 118 12 [3,1,0,0,0,9,5,0,7,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step79628 : Forces 14 118 12 [3,1,11,0,0,9,5,0,7,0,10,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b35492a4a0e25061e68a41842082102),(1,p 0x14a51321071a2108),(2,p 0x162108)] ?_
  decide +kernel

theorem step79629 : Forces 14 118 12 [3,1,0,11,0,9,5,0,7,0,10,6,2] [] Required := by
  refine priced 10000 [(690,p 0x1b35492a520e25062239482c518828c2),(344,p 0x1b2d49264a0e25061e314824418820c2),(345,p 0x172949264a0e21061e294824418818c2)] ?_
  decide +kernel

theorem step127789 : Forces 14 118 13 [3,1,0,0,11,9,5,0,7,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step127790 : Forces 14 118 13 [3,1,12,0,11,9,5,0,7,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step127791 : Forces 14 118 13 [3,1,0,12,11,9,5,0,7,0,10,6,2] [] Required := by
  refine priced 51 [(3,p 0x6cd524a9483894184a0a2c518828c2),(2,p 0x6cd524a928389418420a2c518828c2),(1,p 0x2e52924c941c420c24418820c2)] ?_
  decide +kernel

theorem step127792 : Forces 14 118 13 [3,1,0,0,11,9,5,12,7,0,10,6,2] [] Required := by
  refine priced 10001 [(376,p 0x366a922d4814a38f2c518828c2),(422,p 0x366292294814a38f2c518828c2),(94,p 0xd96a48d24418820c2),(235,p 0xc94a48b24418820c2),(141,p 0xb94a4891c318818c2),(140,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step127793 : Forces 14 118 13 [3,1,0,0,11,9,5,0,7,12,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step79630 : Forces 14 118 12 [3,1,0,0,11,9,5,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step127789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127790⟩, step127791⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127792⟩, True.intro⟩, step127793⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79631 : Forces 14 118 12 [3,1,0,0,0,9,5,11,7,0,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step79632 : Forces 14 118 12 [3,1,0,0,0,9,5,0,7,11,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step41497 : Forces 14 118 11 [3,1,0,0,0,9,5,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step79627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79628⟩, step79629⟩, step79630⟩, True.intro⟩, True.intro⟩, step79631⟩, True.intro⟩, step79632⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22194 : Forces 14 118 10 [3,1,0,0,0,9,5,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step41491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41492⟩, step41493⟩, step41494⟩, True.intro⟩, True.intro⟩, step41495⟩, True.intro⟩, step41496⟩, step41497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22195 : Forces 14 118 10 [3,1,0,0,0,0,5,9,7,0,0,6,2] [] Required := by
  refine priced 10001 [(175,p 0xdb66a92354818a3954d134518828c2),(176,p 0xdb66a922d4814a3934cf2c518828c2),(351,p 0xdb66a92294814a39344f2c518828c2),(526,p 0x36a94a49134b24318818c2),(351,p 0x36a94a48f2cb24318818c2)] ?_
  decide +kernel

theorem step22196 : Forces 14 118 10 [3,1,0,0,0,0,5,0,7,9,0,6,2] [] Required := by
  refine priced 10002 [(175,p 0xd9ab50d5a4b94839544f2c518828c2),(702,p 0xd9ab50d5a4a94839344f2c518828c2),(176,p 0xd9ab50b5a4a9283913cb24418820c2),(175,p 0xd5ac990838f3491c318818c2),(176,p 0x2d6b10840f2c91c318818c2)] ?_
  decide +kernel

theorem step41498 : Forces 14 118 11 [3,1,0,0,0,0,5,0,7,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step41499 : Forces 14 118 11 [3,1,10,0,0,0,5,0,7,0,9,6,2] [] Required := by
  refine priced 9999 [(357,p 0x366a9254941c99e68a41842082102),(357,p 0x366a9254941c99e58a41842082102),(357,p 0x366a924c941c89e58a41842082102),(358,p 0xa94a4884207962108),(2857,p 0x84206962108)] ?_
  decide +kernel

theorem step79633 : Forces 14 118 12 [3,1,0,10,0,0,5,0,7,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step79634 : Forces 14 118 12 [3,1,11,10,0,0,5,0,7,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step79635 : Forces 14 118 12 [3,1,0,10,11,0,5,0,7,0,9,6,2] [] Required := by
  refine priced 10000 [(926,p 0x1b35492a520e4c831439882c518828c2),(185,p 0xb94a493250722398a24418820c2),(185,p 0x14a51325071e318a1c318818c2)] ?_
  decide +kernel

theorem step127794 : Forces 14 118 13 [3,1,0,10,0,11,5,0,7,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step127795 : Forces 14 118 13 [3,1,12,10,0,11,5,0,7,0,9,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step127796 : Forces 14 118 13 [3,1,0,10,12,11,5,0,7,0,9,6,2] [] Required := by
  refine priced 33 [(3,p 0x6cd524a948389418420a2c518828c2),(1,p 0x2e52924c941c420c24418820c2)] ?_
  decide +kernel

theorem step127797 : Forces 14 118 13 [3,1,0,10,0,11,5,12,7,0,9,6,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step127798 : Forces 14 118 13 [3,1,0,10,0,11,5,0,7,12,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step79636 : Forces 14 118 12 [3,1,0,10,0,11,5,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step127794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127795⟩, True.intro⟩, step127796⟩, True.intro⟩, True.intro⟩, step127797⟩, True.intro⟩, step127798⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79637 : Forces 14 118 12 [3,1,0,10,0,0,5,11,7,0,9,6,2] [] Required := by
  refine priced 10001 [(714,p 0x1b354916a40a51c9a239482c518828c2),(715,p 0x5ca52489e294824418818c2)] ?_
  decide +kernel

theorem step79638 : Forces 14 118 12 [3,1,0,10,0,0,5,0,7,11,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step41500 : Forces 14 118 11 [3,1,0,10,0,0,5,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step79633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79634⟩, True.intro⟩, step79635⟩, step79636⟩, True.intro⟩, step79637⟩, True.intro⟩, step79638⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41501 : Forces 14 118 11 [3,1,0,0,10,0,5,0,7,0,9,6,2] [] Required := by
  refine priced 9999 [(952,p 0x366a9254a41c990628f2c518828c2),(477,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step41502 : Forces 14 118 11 [3,1,0,0,0,10,5,0,7,0,9,6,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step41503 : Forces 14 118 11 [3,1,0,0,0,0,5,10,7,0,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step41504 : Forces 14 118 11 [3,1,0,0,0,0,5,0,7,10,9,6,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step22197 : Forces 14 118 10 [3,1,0,0,0,0,5,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step41498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41499⟩, step41500⟩, step41501⟩, step41502⟩, True.intro⟩, step41503⟩, True.intro⟩, step41504⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12007 : Forces 14 118 9 [3,1,0,0,0,0,5,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step22190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22191⟩, step22192⟩, step22193⟩, step22194⟩, True.intro⟩, step22195⟩, True.intro⟩, step22196⟩, step22197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5134 : Forces 14 118 8 [3,1,0,0,0,0,5,0,7,0,0,6,2] [] Required := by
  refine advance 11 13 ?_ step12007
  decide +kernel

theorem step22198 : Forces 14 118 10 [3,1,0,0,0,0,5,0,0,7,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36b94839344f34518828c2),(2,p 0x1b356a2aa9283913cd24418820c2),(2,p 0x356b26990838f3491c318818c2)] ?_
  decide +kernel

theorem step22199 : Forces 14 118 10 [3,1,9,0,0,0,5,0,0,7,0,6,2] [] Required := by
  refine priced 10001 [(513,p 0xd9ab51b54a41c8a268a41852082902),(256,p 0xd9ab51754a41c89e58a41852082102),(513,p 0xd9ab5154c941c89e58841842082102),(513,p 0x5ad64c84207962108),(513,p 0x4c84207962108),(513,p 0x1321081a294a),(256,p 0x294a)] ?_
  decide +kernel

theorem step22200 : Forces 14 118 10 [3,1,0,9,0,0,5,0,0,7,0,6,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b5ca41c9a2394834518828c2),(1,p 0xd9ab51554941c89e314824418820c2)] ?_
  decide +kernel

theorem step22201 : Forces 14 118 10 [3,1,0,0,9,0,5,0,0,7,0,6,2] [] Required := by
  refine priced 10000 [(588,p 0xd9ab51b54a41c990628f2c518828c2),(196,p 0xd9ab51954a41c990628f2c518828c2),(196,p 0xd9ab51554941c890628b24418820c2),(196,p 0xd9ab51554941c88e628b24418820c2),(197,p 0xd96b51544841c78e62891c318818c2)] ?_
  decide +kernel

theorem step41505 : Forces 14 118 11 [3,1,0,0,0,9,5,0,0,7,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step41506 : Forces 14 118 11 [3,1,10,0,0,9,5,0,0,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step41507 : Forces 14 118 11 [3,1,0,10,0,9,5,0,0,7,0,6,2] [] Required := by
  refine priced 10000 [(444,p 0x6cd5a8daa520e290622394834518828c2),(223,p 0x6cd5a8daa520e25062239482c418820c2),(222,p 0x6cd5a8aaa4a0e21061e314824418820c2),(444,p 0x6cd5a8aaa420e21061e314824418820c2)] ?_
  decide +kernel

theorem step79639 : Forces 14 118 12 [3,1,0,0,10,9,5,0,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step79640 : Forces 14 118 12 [3,1,11,0,10,9,5,0,0,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5ad64c84202108)] ?_
  decide +kernel

theorem step79641 : Forces 14 118 12 [3,1,0,11,10,9,5,0,0,7,0,6,2] [] Required := by
  refine priced 17 [(1,p 0x1b356a36a948388418420a34518828c2),(1,p 0x1b356a32a948388418420a2c418820c2)] ?_
  decide +kernel

theorem step79642 : Forces 14 118 12 [3,1,0,0,10,9,5,11,0,7,0,6,2] [] Required := by
  refine priced 10001 [(159,p 0x366ad46cb4a0524e292612928f2c518828c2),(476,p 0x1b356a2e5250292712930f2c518820c2),(635,p 0xd9ab515292812938d24418820c2),(317,p 0x6cb5a8a9294091c318818c2)] ?_
  decide +kernel

theorem step79643 : Forces 14 118 12 [3,1,0,0,10,9,5,0,11,7,0,6,2] [] Required := by
  refine priced 9999 [(952,p 0x366ad435692a520e250610828f2c518828c2),(477,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step79644 : Forces 14 118 12 [3,1,0,0,10,9,5,0,0,7,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step41508 : Forces 14 118 11 [3,1,0,0,10,9,5,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step79639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79640⟩, step79641⟩, True.intro⟩, True.intro⟩, True.intro⟩, step79642⟩, step79643⟩, True.intro⟩, step79644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41509 : Forces 14 118 11 [3,1,0,0,0,9,5,10,0,7,0,6,2] [] Required := by
  refine priced 9996 [(123,p 0x6cd5a8d96940a49c524c4d134618830c2),(494,p 0x6cd5a8b94940a49c4a4c44d24418820c2),(618,p 0x366ad454a4a04a4e44d24418820c2),(246,p 0x366ad454a4a04a4e3cd24418820c2),(124,p 0xb5ac4a523491c318818c2)] ?_
  decide +kernel

theorem step41510 : Forces 14 118 11 [3,1,0,0,0,9,5,0,10,7,0,6,2] [] Required := by
  refine priced 10001 [(189,p 0x6cd5a86ad254a41c520c44f34618828c2),(566,p 0x6cd5a86ad254a41c4a0c44f2c518820c2),(377,p 0x6cd5a85ad254941c4a0c3cd24418820c2),(189,p 0xc5ac42103491c318818c2),(188,p 0xb5ac42103491c318818c2)] ?_
  decide +kernel

theorem step41511 : Forces 14 118 11 [3,1,0,0,0,9,5,0,0,7,10,6,2] [] Required := by
  refine priced 9999 [(333,p 0x1b5ca41c4a0c44f24418820c2),(1000,p 0x174c841c420c3cd24418820c2),(667,p 0x154c841c420c3cb1c318818c2)] ?_
  decide +kernel

theorem step22202 : Forces 14 118 10 [3,1,0,0,0,9,5,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step41505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41506⟩, step41507⟩, step41508⟩, True.intro⟩, True.intro⟩, step41509⟩, step41510⟩, True.intro⟩, step41511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22203 : Forces 14 118 10 [3,1,0,0,0,0,5,9,0,7,0,6,2] [] Required := by
  refine priced 9999 [(208,p 0xd9ab51b2d2814939344f2c518828c2),(209,p 0xd9ab517292814939144d2c518828c2),(208,p 0xd9ab517292814939144d24418820c2),(417,p 0xd9ab515292814939144d24418820c2),(208,p 0xd9ab51529281493913cd24418820c2),(208,p 0xd9ab51529281293913cb24418820c2)] ?_
  decide +kernel

theorem step22204 : Forces 14 118 10 [3,1,0,0,0,0,5,0,9,7,0,6,2] [] Required := by
  refine priced 10002 [(175,p 0xd9ab50d5a4b94839544f2c518828c2),(702,p 0xd9ab50d5a4a94839344f2c518828c2),(176,p 0xd9ab50b5a4a9283913cb24418820c2),(175,p 0xd5ac990838f3491c318818c2),(176,p 0x2d6b10840f2c91c318818c2)] ?_
  decide +kernel

theorem step22205 : Forces 14 118 10 [3,1,0,0,0,0,5,0,0,7,9,6,2] [] Required := by
  refine priced 10001 [(376,p 0x36b94839344f2c518828c2),(422,p 0x32a94839344f2c518828c2),(94,p 0x2e99283913cd24418820c2),(235,p 0x2a99283913cb24418820c2),(141,p 0x2a99083913c91c318818c2),(47,p 0x26990838f3491c318818c2),(93,p 0x990840f2c91c318818c2),(47,p 0x94a4318c)] ?_
  decide +kernel

theorem step12008 : Forces 14 118 9 [3,1,0,0,0,0,5,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step22198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22199⟩, step22200⟩, step22201⟩, step22202⟩, True.intro⟩, step22203⟩, step22204⟩, True.intro⟩, step22205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5135 : Forces 14 118 8 [3,1,0,0,0,0,5,0,0,7,0,6,2] [] Required := by
  refine advance 11 13 ?_ step12008
  decide +kernel

theorem step22206 : Forces 14 118 10 [3,1,0,0,0,0,5,0,0,0,7,6,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6b94839344f34518828c2),(2,p 0xdaaa9283913cd24418820c2),(2,p 0xaa6990838f3491c318818c2)] ?_
  decide +kernel

theorem step22207 : Forces 14 118 10 [3,1,9,0,0,0,5,0,0,0,7,6,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step22208 : Forces 14 118 10 [3,1,0,9,0,0,5,0,0,0,7,6,2] [] Required := by
  refine priced 33 [(2,p 0x6db54a41c9a239482c518828c2),(2,p 0x6d74c941c89e314824418820c2),(1,p 0x5534c841c79629481c318818c2),(1,p 0x4d121071a294a)] ?_
  decide +kernel

theorem step22209 : Forces 14 118 10 [3,1,0,0,9,0,5,0,0,0,7,6,2] [] Required := by
  refine priced 9999 [(833,p 0x6db54a41c990628f2c518828c2),(834,p 0x5d34c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step22210 : Forces 14 118 10 [3,1,0,0,0,9,5,0,0,0,7,6,2] [] Required := by
  refine priced 9999 [(435,p 0x6db54941c4a0c44f24418820c2),(869,p 0x6d74c941c4a0c3cf24418820c2),(435,p 0x2a9a2420e3491c318818c2),(435,p 0x55321081a48e18c4)] ?_
  decide +kernel

theorem step22211 : Forces 14 118 10 [3,1,0,0,0,0,5,9,0,0,7,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x2e992940f2cb1c318818c2),(3334,p 0x5494a46962108)] ?_
  decide +kernel

theorem step41512 : Forces 14 118 11 [3,1,0,0,0,0,5,0,9,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step41513 : Forces 14 118 11 [3,1,10,0,0,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 9999 [(357,p 0x366a9254941c99e68a41842082102),(357,p 0x366a9254941c99e58a41842082102),(357,p 0x366a924c941c89e58a41842082102),(358,p 0xa94a4884207962108),(2857,p 0x84206962108)] ?_
  decide +kernel

theorem step79645 : Forces 14 118 12 [3,1,0,10,0,0,5,0,9,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step79646 : Forces 14 118 12 [3,1,11,10,0,0,5,0,9,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step79647 : Forces 14 118 12 [3,1,0,10,11,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 10000 [(667,p 0x1b35492a520e4c831439882c518828c2),(333,p 0x1b35492a4a0e4c831439882c518828c2),(333,p 0x52944c841c398c1c318818c2),(334,p 0x8420318c)] ?_
  decide +kernel

theorem step79648 : Forces 14 118 12 [3,1,0,10,0,11,5,0,9,0,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b2d49264a0e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step79649 : Forces 14 118 12 [3,1,0,10,0,0,5,11,9,0,7,6,2] [] Required := by
  refine priced 9999 [(833,p 0x1b354916a40a51c9a239482c518828c2),(834,p 0x294a1e294a1c318818c2),(833,p 0x1a294a)] ?_
  decide +kernel

theorem step79650 : Forces 14 118 12 [3,1,0,10,0,0,5,0,9,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step41514 : Forces 14 118 11 [3,1,0,10,0,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step79645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79646⟩, True.intro⟩, step79647⟩, step79648⟩, True.intro⟩, step79649⟩, True.intro⟩, step79650⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79651 : Forces 14 118 12 [3,1,0,0,10,0,5,0,9,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step79652 : Forces 14 118 12 [3,1,11,0,10,0,5,0,9,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step79653 : Forces 14 118 12 [3,1,0,11,10,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 10000 [(667,p 0x1b35492a520e4c831439882c518828c2),(333,p 0x1b35492a4a0e4c831439882c518828c2),(333,p 0x52944c841c398c1c318818c2),(334,p 0x8420318c)] ?_
  decide +kernel

theorem step127799 : Forces 14 118 13 [3,1,0,0,10,11,5,0,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step127800 : Forces 14 118 13 [3,1,12,0,10,11,5,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step127801 : Forces 14 118 13 [3,1,0,12,10,11,5,0,9,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x6cd524a928389418420a2c518828c2),(1,p 0x4210)] ?_
  decide +kernel

theorem step127802 : Forces 14 118 13 [3,1,0,0,10,11,5,12,9,0,7,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step127803 : Forces 14 118 13 [3,1,0,0,10,11,5,0,9,12,7,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step79654 : Forces 14 118 12 [3,1,0,0,10,11,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step127799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127800⟩, step127801⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127802⟩, True.intro⟩, step127803⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79655 : Forces 14 118 12 [3,1,0,0,10,0,5,11,9,0,7,6,2] [] Required := by
  refine priced 9999 [(833,p 0x1b354916a40a51c990628f2c518828c2),(834,p 0xa52878c628b1c318818c2)] ?_
  decide +kernel

theorem step79656 : Forces 14 118 12 [3,1,0,0,10,0,5,0,9,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step41515 : Forces 14 118 11 [3,1,0,0,10,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step79651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79652⟩, step79653⟩, True.intro⟩, step79654⟩, True.intro⟩, step79655⟩, True.intro⟩, step79656⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41516 : Forces 14 118 11 [3,1,0,0,0,10,5,0,9,0,7,6,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step41517 : Forces 14 118 11 [3,1,0,0,0,0,5,10,9,0,7,6,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step41518 : Forces 14 118 11 [3,1,0,0,0,0,5,0,9,10,7,6,2] [] Required := by
  refine priced 58 [(4,p 0xb94839344f34518828c2),(2,p 0xa9283913cd24418820c2),(2,p 0x990838f3491c318818c2)] ?_
  decide +kernel

theorem step22212 : Forces 14 118 10 [3,1,0,0,0,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step41512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41513⟩, step41514⟩, step41515⟩, step41516⟩, True.intro⟩, step41517⟩, True.intro⟩, step41518⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22213 : Forces 14 118 10 [3,1,0,0,0,0,5,0,0,9,7,6,2] [] Required := by
  refine priced 10001 [(376,p 0x36b94839344f2c518828c2),(422,p 0x32a94839344f2c518828c2),(94,p 0x2e99283913cd24418820c2),(235,p 0x2a99283913cb24418820c2),(141,p 0x2a99083913c91c318818c2),(47,p 0x26990838f3491c318818c2),(93,p 0x990840f2c91c318818c2),(47,p 0x94a4318c)] ?_
  decide +kernel

theorem step12009 : Forces 14 118 9 [3,1,0,0,0,0,5,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step22206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22207⟩, step22208⟩, step22209⟩, step22210⟩, True.intro⟩, step22211⟩, step22212⟩, step22213⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5136 : Forces 14 118 8 [3,1,0,0,0,0,5,0,0,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step12009
  decide +kernel

theorem step2174 : Forces 14 118 7 [3,1,0,0,0,0,0,5,0,0,0,0,2] [6] Required := by
  refine priced 58 [(4,p 0xdb6db65a5055344f34518828c2),(2,p 0xdb6daa52504d13cd24418820c2),(2,p 0xdb6aa64a5044f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step2175 : Forces 14 118 7 [3,1,6,0,0,0,0,5,0,0,0,0,2] [] Required := by
  refine priced 10002 [(469,p 0x6db6d72d282a9a268c41852082902),(78,p 0x6db6d72d28269a268c41852082902),(78,p 0x6db6d72d28268a268a41852082902),(703,p 0x6db5d529282289a58841842082102),(235,p 0x6db5d325282269a2108),(78,p 0x6d75532528226962108),(1172,p 0x6d75494a479a294a)] ?_
  decide +kernel

theorem step2176 : Forces 14 118 7 [3,1,0,6,0,0,0,5,0,0,0,0,2] [] Required := by
  refine priced 10000 [(312,p 0x6db6db35282a9a2414834618828c2),(313,p 0x6db6db2d282a9a241482c518828c2),(625,p 0x6db65525282689a314824418820c2)] ?_
  decide +kernel

theorem step5137 : Forces 14 118 8 [3,1,0,0,6,0,0,5,0,0,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db6db2d282a990628f34518828c2),(2,p 0x6db6d529282688e628d24418820c2),(2,p 0x6db55325282278c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step5138 : Forces 14 118 8 [3,1,7,0,6,0,0,5,0,0,0,0,2] [] Required := by
  refine priced 10000 [(833,p 0x36db6b96941344831468a41852082902),(278,p 0x36db6a94941344831468a41852082902),(556,p 0x1b5d54c94a089a318a),(555,p 0x1b5d54c94a079a318a),(556,p 0x6d75494a439ce)] ?_
  decide +kernel

theorem step5139 : Forces 14 118 8 [3,1,0,7,6,0,0,5,0,0,0,0,2] [] Required := by
  refine priced 84 [(1,p 0x36db6d9694154c8314418834618828c2),(6,p 0x36db6d9694154c8314398834518828c2),(1,p 0x36db6a949413448314398834518828c2),(1,p 0x1b6d54c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step5140 : Forces 14 118 8 [3,1,0,0,6,7,0,5,0,0,0,0,2] [] Required := by
  refine priced 10003 [(115,p 0x36db6d9a941728e61472913c718830c2),(345,p 0x36db6d9a941524e612728f34618830c2),(230,p 0x36db6b94941320e610728d2c518828c2),(230,p 0x36db6a94941320e610728d24418818c2),(114,p 0x1b6d74c94a088e730b1c318818c2),(230,p 0x1b6d74c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step5141 : Forces 14 118 8 [3,1,0,0,6,0,7,5,0,0,0,0,2] [] Required := by
  refine priced 9998 [(72,p 0x36db6d96940a49c99262912c518828c2),(73,p 0x36db6d96940a49c992628f2c518828c2),(72,p 0x36db6b96940a49c990628f2c518828c2),(725,p 0x36db6b96940a49c990628d2c518828c2),(72,p 0x36db6b94940949c990628d2c518828c2),(290,p 0x1b6d74c94a088e628b1c318818c2),(145,p 0xdae5294),(363,p 0x325ad6)] ?_
  decide +kernel

theorem step5142 : Forces 14 118 8 [3,1,0,0,6,0,0,5,7,0,0,0,2] [] Required := by
  refine priced 5002 [(435,p 0x36db66a922d482a990628f34518828c2),(217,p 0x6db294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step5143 : Forces 14 118 8 [3,1,0,0,6,0,0,5,0,7,0,0,2] [] Required := by
  refine priced 10002 [(271,p 0x36d9ab51b35282ea92629134618830c2),(147,p 0x36d9ab51b2d282a990628d2c518828c2),(487,p 0x36d9ab517292826890628d2c518828c2),(27,p 0x36d9ab51529282688e628b1c318818c2),(223,p 0x36d9ab51529282288e628b1c318818c2),(98,p 0x365ad6252922318c1c318818c2)] ?_
  decide +kernel

theorem step5144 : Forces 14 118 8 [3,1,0,0,6,0,0,5,0,0,7,0,2] [] Required := by
  refine priced 10000 [(833,p 0x366b166db2d2826990628f2c518828c2),(834,p 0x366b165d325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step12010 : Forces 14 118 9 [3,1,0,0,6,0,0,5,0,0,0,7,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a990628f34518828c2),(2,p 0x1b6d529282688e628d24418820c2),(2,p 0x1b55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step12011 : Forces 14 118 9 [3,1,8,0,6,0,0,5,0,0,0,7,2] [] Required := by
  refine collision 1 3 11 13 9 ?_
  decide +kernel

theorem step12012 : Forces 14 118 9 [3,1,0,8,6,0,0,5,0,0,0,7,2] [] Required := by
  refine priced 10000 [(167,p 0xdb6d9694154c9314418834618828c2),(500,p 0xdb6d9694154c8314398834518828c2),(166,p 0xdb6c9694154c8314398834518828c2),(167,p 0xdb6a94941344831431882c518828c2)] ?_
  decide +kernel

theorem step12013 : Forces 14 118 9 [3,1,0,0,6,8,0,5,0,0,0,7,2] [] Required := by
  refine priced 10004 [(435,p 0xdb6d9a941528e612729134618830c2),(435,p 0xdb6b94941320e610728d2c518820c2),(434,p 0x6d74c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step12014 : Forces 14 118 9 [3,1,0,0,6,0,8,5,0,0,0,7,2] [] Required := by
  refine priced 10002 [(412,p 0xdb6d96940a49c992628f2c518828c2),(235,p 0xdb6b94940a49c990628d2c518828c2),(353,p 0xdb6b94940949c890628d2c518820c2),(59,p 0xdb6a94940949c890628b24418818c2),(59,p 0x6d75494a088e628b1c318818c2),(294,p 0x6d74c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step12015 : Forces 14 118 9 [3,1,0,0,6,0,0,5,8,0,0,7,2] [] Required := by
  refine priced 9998 [(316,p 0xdb66a9231482a992628f34618830c2),(105,p 0xdb66a9231482a992628f34518828c2),(263,p 0xdb66a922d482a990628f34518828c2),(105,p 0xdb66a922d482a990628d2c518828c2),(369,p 0x6d529492678c628b1c318818c2),(158,p 0x6ca52888c63091c318818c2)] ?_
  decide +kernel

theorem step12016 : Forces 14 118 9 [3,1,0,0,6,0,0,5,0,8,0,7,2] [] Required := by
  refine priced 10000 [(190,p 0xd9ab51b35282ea94629134618830c2),(178,p 0xd9ab51b2d282a990628d2c518828c2),(12,p 0xd9ab51729282a890628d2c518820c2),(672,p 0xd9ab517292826890628d2c518820c2),(51,p 0xd9ab51529282288e628b1c318818c2),(164,p 0xd96b51525282278c62891c318818c2)] ?_
  decide +kernel

theorem step12017 : Forces 14 118 9 [3,1,0,0,6,0,0,5,0,0,8,7,2] [] Required := by
  refine priced 9999 [(238,p 0x6db35282e992629134618830c2),(238,p 0x6db31282a990628f2c518828c2),(357,p 0x6d7292826890628d2c518820c2),(596,p 0x5d325282278c628b1c318818c2),(119,p 0x55325282268c628b1c318818c2)] ?_
  decide +kernel

theorem step5145 : Forces 14 118 8 [3,1,0,0,6,0,0,5,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step12010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12011⟩, step12012⟩, True.intro⟩, step12013⟩, step12014⟩, True.intro⟩, step12015⟩, step12016⟩, step12017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2177 : Forces 14 118 7 [3,1,0,0,6,0,0,5,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step5137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5138⟩, step5139⟩, True.intro⟩, step5140⟩, step5141⟩, True.intro⟩, step5142⟩, step5143⟩, step5144⟩, step5145⟩, True.intro⟩
  decide +kernel

end Pure14L118
