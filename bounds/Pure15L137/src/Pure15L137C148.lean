import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2427 : Forces 15 137 10 [1,3,0,0,0,0,6,0,0,0,0,8,5,2] [9] Required := by
  refine priced 58 [(4,p 0x3aeb2b94839344f34518828c2),(2,p 0x3abaea9283913cd24418820c2),(2,p 0x2eaaa990838f3491c318818c2)] ?_
  decide +kernel

theorem step2428 : Forces 15 137 10 [1,3,9,0,0,0,6,0,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 11 13 13 ?_
  decide +kernel

theorem step5458 : Forces 15 137 11 [1,3,0,9,0,0,6,0,0,0,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d7595ca41c9a2394834518828c2),(2,p 0x1d5d754941c89e314824418820c2),(2,p 0x5d555321071e314a1c318818c2)] ?_
  decide +kernel

theorem step5459 : Forces 15 137 11 [1,3,10,9,0,0,6,0,0,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

theorem step5460 : Forces 15 137 11 [1,3,0,9,10,0,6,0,0,0,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0xebabaa520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step5461 : Forces 15 137 11 [1,3,0,9,0,10,6,0,0,0,0,8,5,2] [] Required := by
  refine priced 10001 [(270,p 0xebacaa520e250622394834518828c2),(271,p 0xebabaa520e25062239482c518828c2),(810,p 0xeb2aaa4a0e21061e314824418820c2),(271,p 0x154c8420294a),(540,p 0x2a4a52)] ?_
  decide +kernel

theorem step5462 : Forces 15 137 11 [1,3,0,9,0,0,6,10,0,0,0,8,5,2] [] Required := by
  refine priced 10001 [(769,p 0xebab94940a49c9a239482c518828c2),(86,p 0xebab94940a49c99e314824418820c2),(427,p 0xeaea94940949c89e294824418820c2),(171,p 0x5d525291e294a),(427,p 0x2a4a52)] ?_
  decide +kernel

theorem step12451 : Forces 15 137 12 [1,3,0,9,0,0,6,0,10,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c9a2394834518828c2),(2,p 0xeae5a9254941c89e314824418820c2),(2,p 0x2ea94a49321071e314a1c318818c2)] ?_
  decide +kernel

theorem step12452 : Forces 15 137 12 [1,3,11,9,0,0,6,0,10,0,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step12453 : Forces 15 137 12 [1,3,0,9,11,0,6,0,10,0,0,8,5,2] [] Required := by
  refine priced 10000 [(741,p 0x75d31492a520e4c831439882c518828c2),(370,p 0x7592d492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step12454 : Forces 15 137 12 [1,3,0,9,0,11,6,0,10,0,0,8,5,2] [] Required := by
  refine priced 10000 [(667,p 0x75d31492a520e25062239482c518828c2),(666,p 0x75729492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step12455 : Forces 15 137 12 [1,3,0,9,0,0,6,11,10,0,0,8,5,2] [] Required := by
  refine priced 10000 [(667,p 0x75d314914a40a51c9a239482c518828c2),(666,p 0x3ab94a48a52089e314824418820c2)] ?_
  decide +kernel

theorem step22662 : Forces 15 137 13 [1,3,0,9,0,0,6,0,10,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c9a2394834518828c2),(2,p 0x74b5a85ad254941c89e314824418820c2),(2,p 0x16b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step22663 : Forces 15 137 13 [1,3,12,9,0,0,6,0,10,11,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step22664 : Forces 15 137 13 [1,3,0,9,12,0,6,0,10,11,0,8,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step36618 : Forces 15 137 15 [1,3,0,9,0,12,6,0,10,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step36619 : Forces 15 137 15 [1,3,14,9,0,12,6,0,10,11,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step36620 : Forces 15 137 15 [1,3,0,9,14,12,6,0,10,11,0,8,5,2] [] Required := by
  refine priced 10 [(1,p 0xe9cb50c5a4a948389418420a2c518828c2),(1,p 0x842018c6)] ?_
  decide +kernel

theorem step41140 : Forces 15 137 17 [1,3,0,9,0,12,6,14,10,11,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step41141 : Forces 15 137 17 [1,3,16,9,0,12,6,14,10,11,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step42238 : Forces 15 137 18 [1,3,0,9,16,12,6,14,10,11,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42239 : Forces 15 137 18 [1,3,17,9,16,12,6,14,10,11,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step42240 : Forces 15 137 18 [1,3,0,9,16,12,6,14,10,11,17,8,5,2] [] Required := by
  refine collision 5 8 10 14 32 ?_
  decide +kernel

theorem step41142 : Forces 15 137 17 [1,3,0,9,16,12,6,14,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step42238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42239⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42240⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41143 : Forces 15 137 17 [1,3,0,9,0,12,6,14,10,11,16,8,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step39372 : Forces 15 137 16 [1,3,0,9,0,12,6,14,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step41140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41141⟩, True.intro⟩, step41142⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36621 : Forces 15 137 15 [1,3,0,9,0,12,6,14,10,11,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39372
  decide +kernel

theorem step36622 : Forces 15 137 15 [1,3,0,9,0,12,6,0,10,11,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step31444 : Forces 15 137 14 [1,3,0,9,0,12,6,0,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step36618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36619⟩, True.intro⟩, step36620⟩, True.intro⟩, True.intro⟩, step36621⟩, True.intro⟩, True.intro⟩, step36622⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22665 : Forces 15 137 13 [1,3,0,9,0,12,6,0,10,11,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31444
  decide +kernel

theorem step22666 : Forces 15 137 13 [1,3,0,9,0,0,6,12,10,11,0,8,5,2] [] Required := by
  refine priced 10003 [(702,p 0xe9cb50c5a49a239482c518828c2),(351,p 0xe98b50b5a499e314824418820c2),(526,p 0xb5ac79629481c318818c2),(175,p 0x1a294a)] ?_
  decide +kernel

theorem step22667 : Forces 15 137 13 [1,3,0,9,0,0,6,0,10,11,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step12456 : Forces 15 137 12 [1,3,0,9,0,0,6,0,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step22662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22663⟩, True.intro⟩, step22664⟩, step22665⟩, True.intro⟩, step22666⟩, True.intro⟩, True.intro⟩, step22667⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12457 : Forces 15 137 12 [1,3,0,9,0,0,6,0,10,0,11,8,5,2] [] Required := by
  refine priced 10004 [(556,p 0x3a6a925ca41c9a239482c518828c2),(833,p 0x2e5a924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step5463 : Forces 15 137 11 [1,3,0,9,0,0,6,0,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step12451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12452⟩, True.intro⟩, step12453⟩, step12454⟩, True.intro⟩, step12455⟩, True.intro⟩, step12456⟩, step12457⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5464 : Forces 15 137 11 [1,3,0,9,0,0,6,0,0,10,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0xe9cb51954a41c9a239482c518828c2),(477,p 0x5ad655121071e294a1c318818c2),(476,p 0x4c8420318c)] ?_
  decide +kernel

theorem step5465 : Forces 15 137 11 [1,3,0,9,0,0,6,0,0,0,10,8,5,2] [] Required := by
  refine priced 9999 [(769,p 0x75954a41c9a239482c518828c2),(513,p 0x6554c941c89e294824418820c2),(256,p 0x154d121071a294a)] ?_
  decide +kernel

theorem step2429 : Forces 15 137 10 [1,3,0,9,0,0,6,0,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step5458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5459⟩, True.intro⟩, step5460⟩, step5461⟩, True.intro⟩, step5462⟩, step5463⟩, step5464⟩, step5465⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2430 : Forces 15 137 10 [1,3,0,0,9,0,6,0,0,0,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d75954a41c990628f2c518828c2),(834,p 0x195554c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step2431 : Forces 15 137 10 [1,3,0,0,0,9,6,0,0,0,0,8,5,2] [] Required := by
  refine collision 5 7 11 14 15 ?_
  decide +kernel

theorem step2432 : Forces 15 137 10 [1,3,0,0,0,0,6,9,0,0,0,8,5,2] [] Required := by
  refine collision 6 8 11 14 15 ?_
  decide +kernel

theorem step5466 : Forces 15 137 11 [1,3,0,0,0,0,6,0,9,0,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d74c524b94839344f34518828c2),(2,p 0x1d5cb524a9283913cd24418820c2),(2,p 0x1754a524990838f3491c318818c2)] ?_
  decide +kernel

theorem step5467 : Forces 15 137 11 [1,3,10,0,0,0,6,0,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

theorem step12458 : Forces 15 137 12 [1,3,0,10,0,0,6,0,9,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c9a2394834518828c2),(2,p 0xeae5a9254941c89e314824418820c2),(2,p 0x2ea94a49321071e314a1c318818c2)] ?_
  decide +kernel

theorem step12459 : Forces 15 137 12 [1,3,11,10,0,0,6,0,9,0,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step12460 : Forces 15 137 12 [1,3,0,10,11,0,6,0,9,0,0,8,5,2] [] Required := by
  refine priced 10000 [(741,p 0x75d31492a520e4c831439882c518828c2),(370,p 0x7592d492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step22668 : Forces 15 137 13 [1,3,0,10,0,11,6,0,9,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step22669 : Forces 15 137 13 [1,3,12,10,0,11,6,0,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step22670 : Forces 15 137 13 [1,3,0,10,12,11,6,0,9,0,0,8,5,2] [] Required := by
  refine priced 10000 [(556,p 0x1d74c524a948389418420a2c518828c2),(555,p 0x1d6cb524a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step22671 : Forces 15 137 13 [1,3,0,10,0,11,6,12,9,0,0,8,5,2] [] Required := by
  refine priced 13 [(1,p 0x1d64b524529029472239482c418820c2),(1,p 0xeae5a9229481e314824418820c2)] ?_
  decide +kernel

theorem step36623 : Forces 15 137 15 [1,3,0,10,0,11,6,0,9,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step36624 : Forces 15 137 15 [1,3,14,10,0,11,6,0,9,12,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step41144 : Forces 15 137 17 [1,3,0,10,14,11,6,0,9,12,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4b948389418420a34518828c2),(2,p 0x74b5a85ad254941c420c24418820c2),(2,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step41145 : Forces 15 137 17 [1,3,16,10,14,11,6,0,9,12,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac4210)] ?_
  decide +kernel

theorem step41146 : Forces 15 137 17 [1,3,0,10,14,11,6,16,9,12,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step41147 : Forces 15 137 17 [1,3,0,10,14,11,6,0,9,12,16,8,5,2] [] Required := by
  refine collision 4 7 10 14 31 ?_
  decide +kernel

theorem step39373 : Forces 15 137 16 [1,3,0,10,14,11,6,0,9,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step41144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41145⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41146⟩, True.intro⟩, True.intro⟩, step41147⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36625 : Forces 15 137 15 [1,3,0,10,14,11,6,0,9,12,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39373
  decide +kernel

theorem step41148 : Forces 15 137 17 [1,3,0,10,0,11,6,14,9,12,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step41149 : Forces 15 137 17 [1,3,16,10,0,11,6,14,9,12,0,8,5,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step42476 : Forces 15 137 19 [1,3,0,10,16,11,6,14,9,12,0,8,5,2] [18] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42477 : Forces 15 137 19 [1,3,18,10,16,11,6,14,9,12,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step42478 : Forces 15 137 19 [1,3,0,10,16,11,6,14,9,12,18,8,5,2] [] Required := by
  refine collision 4 7 10 14 33 ?_
  decide +kernel

theorem step42241 : Forces 15 137 18 [1,3,0,10,16,11,6,14,9,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step42476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42477⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42478⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41150 : Forces 15 137 17 [1,3,0,10,16,11,6,14,9,12,0,8,5,2] [] Required := by
  refine advance 5 7 ?_ step42241
  decide +kernel

theorem step41151 : Forces 15 137 17 [1,3,0,10,0,11,6,14,9,12,16,8,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step39374 : Forces 15 137 16 [1,3,0,10,0,11,6,14,9,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step41148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41149⟩, True.intro⟩, step41150⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41151⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36626 : Forces 15 137 15 [1,3,0,10,0,11,6,14,9,12,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39374
  decide +kernel

theorem step36627 : Forces 15 137 15 [1,3,0,10,0,11,6,0,9,12,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step31445 : Forces 15 137 14 [1,3,0,10,0,11,6,0,9,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step36623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36624⟩, True.intro⟩, step36625⟩, True.intro⟩, True.intro⟩, step36626⟩, True.intro⟩, True.intro⟩, step36627⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22672 : Forces 15 137 13 [1,3,0,10,0,11,6,0,9,12,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31445
  decide +kernel

theorem step22673 : Forces 15 137 13 [1,3,0,10,0,11,6,0,9,0,12,8,5,2] [] Required := by
  refine priced 10003 [(556,p 0x1d2d492a4a0e25061e394824418820c2),(1111,p 0x192d49264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step12461 : Forces 15 137 12 [1,3,0,10,0,11,6,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step22668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22669⟩, True.intro⟩, step22670⟩, True.intro⟩, True.intro⟩, step22671⟩, True.intro⟩, step22672⟩, step22673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12462 : Forces 15 137 12 [1,3,0,10,0,0,6,11,9,0,0,8,5,2] [] Required := by
  refine priced 10001 [(667,p 0x75d314914a40a51c9a239482c518828c2),(666,p 0x3ab94a48a52089e294824418820c2),(667,p 0x294a1a294a)] ?_
  decide +kernel

theorem step22674 : Forces 15 137 13 [1,3,0,10,0,0,6,0,9,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c9a2394834518828c2),(2,p 0x74b5a85ad254941c89e314824418820c2),(2,p 0x16b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step22675 : Forces 15 137 13 [1,3,12,10,0,0,6,0,9,11,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step22676 : Forces 15 137 13 [1,3,0,10,12,0,6,0,9,11,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x3a72d42d692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step36628 : Forces 15 137 15 [1,3,0,10,0,12,6,0,9,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step36629 : Forces 15 137 15 [1,3,14,10,0,12,6,0,9,11,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step41152 : Forces 15 137 17 [1,3,0,10,14,12,6,0,9,11,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4b948389418420a34518828c2),(2,p 0x74b5a85ad254941c420c24418820c2),(2,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step41153 : Forces 15 137 17 [1,3,16,10,14,12,6,0,9,11,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step41154 : Forces 15 137 17 [1,3,0,10,14,12,6,16,9,11,0,8,5,2] [] Required := by
  refine collision 3 6 7 10 36 ?_
  decide +kernel

theorem step41155 : Forces 15 137 17 [1,3,0,10,14,12,6,0,9,11,16,8,5,2] [] Required := by
  refine collision 3 5 10 12 24 ?_
  decide +kernel

theorem step39375 : Forces 15 137 16 [1,3,0,10,14,12,6,0,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step41152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41153⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41154⟩, True.intro⟩, True.intro⟩, step41155⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36630 : Forces 15 137 15 [1,3,0,10,14,12,6,0,9,11,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39375
  decide +kernel

theorem step36631 : Forces 15 137 15 [1,3,0,10,0,12,6,14,9,11,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step36632 : Forces 15 137 15 [1,3,0,10,0,12,6,0,9,11,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step31446 : Forces 15 137 14 [1,3,0,10,0,12,6,0,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step36628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36629⟩, True.intro⟩, step36630⟩, True.intro⟩, True.intro⟩, step36631⟩, True.intro⟩, True.intro⟩, step36632⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22677 : Forces 15 137 13 [1,3,0,10,0,12,6,0,9,11,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31446
  decide +kernel

theorem step22678 : Forces 15 137 13 [1,3,0,10,0,0,6,12,9,11,0,8,5,2] [] Required := by
  refine priced 10003 [(702,p 0xe9cb50c5a49a239482c518828c2),(351,p 0xe98b50b5a499e314824418820c2),(526,p 0xb5ac79629481c318818c2),(175,p 0x1a294a)] ?_
  decide +kernel

theorem step22679 : Forces 15 137 13 [1,3,0,10,0,0,6,0,9,11,12,8,5,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step12463 : Forces 15 137 12 [1,3,0,10,0,0,6,0,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step22674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22675⟩, True.intro⟩, step22676⟩, step22677⟩, True.intro⟩, step22678⟩, True.intro⟩, True.intro⟩, step22679⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12464 : Forces 15 137 12 [1,3,0,10,0,0,6,0,9,0,11,8,5,2] [] Required := by
  refine priced 10004 [(556,p 0x3a6a925ca41c9a239482c518828c2),(833,p 0x2e5a924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step5468 : Forces 15 137 11 [1,3,0,10,0,0,6,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step12458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12459⟩, True.intro⟩, step12460⟩, step12461⟩, True.intro⟩, step12462⟩, True.intro⟩, step12463⟩, step12464⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5469 : Forces 15 137 11 [1,3,0,0,10,0,6,0,9,0,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0xeba629254a41c990628f2c518828c2),(834,p 0xcaa52924c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step12465 : Forces 15 137 12 [1,3,0,0,0,10,6,0,9,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c4a0c44f34518828c2),(2,p 0xeae5a9254941c420c3cd24418820c2),(2,p 0x5d5294926420e3491c318818c2)] ?_
  decide +kernel

theorem step12466 : Forces 15 137 12 [1,3,11,0,0,10,6,0,9,0,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step22680 : Forces 15 137 13 [1,3,0,11,0,10,6,0,9,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step22681 : Forces 15 137 13 [1,3,12,11,0,10,6,0,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step22682 : Forces 15 137 13 [1,3,0,11,12,10,6,0,9,0,0,8,5,2] [] Required := by
  refine priced 10000 [(556,p 0x1d74c524a948389418420a2c518828c2),(555,p 0x1d6cb524a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step22683 : Forces 15 137 13 [1,3,0,11,0,10,6,12,9,0,0,8,5,2] [] Required := by
  refine priced 13 [(1,p 0x1d64b524529029472239482c418820c2),(1,p 0xeae5a9229481e314824418820c2)] ?_
  decide +kernel

theorem step36633 : Forces 15 137 15 [1,3,0,11,0,10,6,0,9,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step36634 : Forces 15 137 15 [1,3,14,11,0,10,6,0,9,12,0,8,5,2] [] Required := by
  refine priced 10002 [(476,p 0x3a5ad42d692a4a0e21061e3148),(953,p 0xe96b51325071e3148),(476,p 0x5ad64c841c314a),(1905,p 0x16b588420294a)] ?_
  decide +kernel

theorem step42242 : Forces 15 137 18 [1,3,0,11,14,10,6,0,9,12,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4b948389418420a34518828c2),(2,p 0x74b5a85ad254941c420c24418820c2),(2,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step42243 : Forces 15 137 18 [1,3,17,11,14,10,6,0,9,12,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step42479 : Forces 15 137 19 [1,3,0,11,14,10,6,17,9,12,0,8,5,2] [18] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42480 : Forces 15 137 19 [1,3,18,11,14,10,6,17,9,12,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step42481 : Forces 15 137 19 [1,3,0,11,14,10,6,17,9,12,18,8,5,2] [] Required := by
  refine collision 5 8 10 14 33 ?_
  decide +kernel

theorem step42244 : Forces 15 137 18 [1,3,0,11,14,10,6,17,9,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step42479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42480⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42481⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42245 : Forces 15 137 18 [1,3,0,11,14,10,6,0,9,12,17,8,5,2] [] Required := by
  refine collision 4 7 10 13 30 ?_
  decide +kernel

theorem step41156 : Forces 15 137 17 [1,3,0,11,14,10,6,0,9,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step42242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42243⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42244⟩, True.intro⟩, True.intro⟩, step42245⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39376 : Forces 15 137 16 [1,3,0,11,14,10,6,0,9,12,0,8,5,2] [] Required := by
  refine advance 5 7 ?_ step41156
  decide +kernel

theorem step36635 : Forces 15 137 15 [1,3,0,11,14,10,6,0,9,12,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39376
  decide +kernel

theorem step36636 : Forces 15 137 15 [1,3,0,11,0,10,6,14,9,12,0,8,5,2] [] Required := by
  refine priced 9999 [(1333,p 0x3a62d42d691e314824418820c2),(667,p 0xb5ac314a1c318818c2),(2000,p 0x294a)] ?_
  decide +kernel

theorem step36637 : Forces 15 137 15 [1,3,0,11,0,10,6,0,9,12,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step31447 : Forces 15 137 14 [1,3,0,11,0,10,6,0,9,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step36633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36634⟩, True.intro⟩, step36635⟩, True.intro⟩, True.intro⟩, step36636⟩, True.intro⟩, True.intro⟩, step36637⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22684 : Forces 15 137 13 [1,3,0,11,0,10,6,0,9,12,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31447
  decide +kernel

theorem step22685 : Forces 15 137 13 [1,3,0,11,0,10,6,0,9,0,12,8,5,2] [] Required := by
  refine priced 10003 [(556,p 0x1d2d492a4a0e25061e394824418820c2),(1111,p 0x192d49264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step12467 : Forces 15 137 12 [1,3,0,11,0,10,6,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step22680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22681⟩, True.intro⟩, step22682⟩, True.intro⟩, True.intro⟩, step22683⟩, True.intro⟩, step22684⟩, step22685⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12468 : Forces 15 137 12 [1,3,0,0,11,10,6,0,9,0,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x75d31492a520e250610828f2c518828c2),(834,p 0x1954a524990838b1c318818c2)] ?_
  decide +kernel

theorem step12469 : Forces 15 137 12 [1,3,0,0,0,10,6,11,9,0,0,8,5,2] [] Required := by
  refine priced 10002 [(952,p 0x3ac96a48a520528e44f24418820c2),(477,p 0x1d5cb52452903cd24418820c2),(476,p 0xbaa52923491c318818c2)] ?_
  decide +kernel

theorem step22686 : Forces 15 137 13 [1,3,0,0,0,10,6,0,9,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x74b5a85ad254941c420c3cd24418820c2),(2,p 0x2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step22687 : Forces 15 137 13 [1,3,12,0,0,10,6,0,9,11,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step36638 : Forces 15 137 15 [1,3,0,12,0,10,6,0,9,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step36639 : Forces 15 137 15 [1,3,14,12,0,10,6,0,9,11,0,8,5,2] [] Required := by
  refine priced 10002 [(476,p 0x3a5ad42d692a4a0e21061e3148),(953,p 0xe96b51325071e3148),(476,p 0x5ad64c841c314a),(1905,p 0x16b588420294a)] ?_
  decide +kernel

theorem step42246 : Forces 15 137 18 [1,3,0,12,14,10,6,0,9,11,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4b948389418420a34518828c2),(2,p 0x74b5a85ad254941c420c24418820c2),(2,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step42247 : Forces 15 137 18 [1,3,17,12,14,10,6,0,9,11,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step42248 : Forces 15 137 18 [1,3,0,12,14,10,6,17,9,11,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 26 ?_
  decide +kernel

theorem step42249 : Forces 15 137 18 [1,3,0,12,14,10,6,0,9,11,17,8,5,2] [] Required := by
  refine collision 4 7 10 13 30 ?_
  decide +kernel

theorem step41157 : Forces 15 137 17 [1,3,0,12,14,10,6,0,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step42246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42248⟩, True.intro⟩, True.intro⟩, step42249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39377 : Forces 15 137 16 [1,3,0,12,14,10,6,0,9,11,0,8,5,2] [] Required := by
  refine advance 5 7 ?_ step41157
  decide +kernel

theorem step36640 : Forces 15 137 15 [1,3,0,12,14,10,6,0,9,11,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39377
  decide +kernel

theorem step36641 : Forces 15 137 15 [1,3,0,12,0,10,6,14,9,11,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step36642 : Forces 15 137 15 [1,3,0,12,0,10,6,0,9,11,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step31448 : Forces 15 137 14 [1,3,0,12,0,10,6,0,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step36638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36639⟩, True.intro⟩, step36640⟩, True.intro⟩, True.intro⟩, step36641⟩, True.intro⟩, True.intro⟩, step36642⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22688 : Forces 15 137 13 [1,3,0,12,0,10,6,0,9,11,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31448
  decide +kernel

theorem step36643 : Forces 15 137 15 [1,3,0,0,12,10,6,0,9,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250610828f34518828c2),(2,p 0x1d2d6a16b495250710830d24418820c2),(2,p 0xb5ac99083891c318818c2)] ?_
  decide +kernel

theorem step36644 : Forces 15 137 15 [1,3,14,0,12,10,6,0,9,11,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0xe9ab50b5a4a94838841858a41852082902),(834,p 0x5ad644841c2108),(2500,p 0x16b5884202108)] ?_
  decide +kernel

theorem step36645 : Forces 15 137 15 [1,3,0,14,12,10,6,0,9,11,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0xe9cb50c5a4a948389418420a2c518828c2),(477,p 0x2d6b22420e1c318818c2),(476,p 0x4210)] ?_
  decide +kernel

theorem step36646 : Forces 15 137 15 [1,3,0,0,12,10,6,14,9,11,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step36647 : Forces 15 137 15 [1,3,0,0,12,10,6,0,9,11,14,8,5,2] [] Required := by
  refine collision 4 6 10 12 22 ?_
  decide +kernel

theorem step31449 : Forces 15 137 14 [1,3,0,0,12,10,6,0,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step36643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36644⟩, step36645⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36646⟩, True.intro⟩, True.intro⟩, step36647⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22689 : Forces 15 137 13 [1,3,0,0,12,10,6,0,9,11,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31449
  decide +kernel

theorem step22690 : Forces 15 137 13 [1,3,0,0,0,10,6,12,9,11,0,8,5,2] [] Required := by
  refine priced 10004 [(345,p 0xe9cb50e5a462d04d134618830c2),(460,p 0x74e5a85ad244d24418820c2),(1034,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step22691 : Forces 15 137 13 [1,3,0,0,0,10,6,0,9,11,12,8,5,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step12470 : Forces 15 137 12 [1,3,0,0,0,10,6,0,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step22686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22687⟩, step22688⟩, step22689⟩, True.intro⟩, True.intro⟩, step22690⟩, True.intro⟩, True.intro⟩, step22691⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12471 : Forces 15 137 12 [1,3,0,0,0,10,6,0,9,0,11,8,5,2] [] Required := by
  refine priced 10001 [(395,p 0x3a629254941c4a0c44f2c418820c2),(921,p 0x325a924c941c420c3cd24418820c2),(131,p 0x2e5a924c941c420c3cd24318818c2),(132,p 0x2e5a924c941c420c3cb1c318818c2),(132,p 0x2e52924c841c420c3cb1c318818c2),(131,p 0x17294926420e3cb1c318818c2)] ?_
  decide +kernel

theorem step5470 : Forces 15 137 11 [1,3,0,0,0,10,6,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step12465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12466⟩, step12467⟩, step12468⟩, True.intro⟩, True.intro⟩, step12469⟩, True.intro⟩, step12470⟩, step12471⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5471 : Forces 15 137 11 [1,3,0,0,0,0,6,10,9,0,0,8,5,2] [] Required := by
  refine priced 10003 [(556,p 0xeba6292294814a39344f2c518828c2),(555,p 0xeae5292294814a3913cb24418820c2),(556,p 0x32a94a48f34b1c318818c2),(555,p 0x5ca5286962108)] ?_
  decide +kernel

theorem step12472 : Forces 15 137 12 [1,3,0,0,0,0,6,0,9,10,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4b94839344f34518828c2),(2,p 0xe96b50b5a4a9283913cd24418820c2),(2,p 0xb5ac990838f3491c318818c2)] ?_
  decide +kernel

theorem step12473 : Forces 15 137 12 [1,3,11,0,0,0,6,0,9,10,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step22692 : Forces 15 137 13 [1,3,0,11,0,0,6,0,9,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c9a2394834518828c2),(2,p 0x74b5a85ad254941c89e314824418820c2),(2,p 0x16b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step22693 : Forces 15 137 13 [1,3,12,11,0,0,6,0,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step22694 : Forces 15 137 13 [1,3,0,11,12,0,6,0,9,10,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x3a72d42d692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step36648 : Forces 15 137 15 [1,3,0,11,0,12,6,0,9,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step36649 : Forces 15 137 15 [1,3,14,11,0,12,6,0,9,10,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step36650 : Forces 15 137 15 [1,3,0,11,14,12,6,0,9,10,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0xe9cb50c5a4a948389418420a2c518828c2),(477,p 0x2d6b22420e1c318818c2),(476,p 0x4210)] ?_
  decide +kernel

theorem step36651 : Forces 15 137 15 [1,3,0,11,0,12,6,14,9,10,0,8,5,2] [] Required := by
  refine priced 9999 [(1333,p 0x3a62d42d691e314824418820c2),(667,p 0xb5ac294a1c318818c2),(2667,p 0x294a)] ?_
  decide +kernel

theorem step36652 : Forces 15 137 15 [1,3,0,11,0,12,6,0,9,10,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step31450 : Forces 15 137 14 [1,3,0,11,0,12,6,0,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step36648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36649⟩, True.intro⟩, step36650⟩, True.intro⟩, True.intro⟩, step36651⟩, True.intro⟩, True.intro⟩, step36652⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22695 : Forces 15 137 13 [1,3,0,11,0,12,6,0,9,10,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31450
  decide +kernel

theorem step22696 : Forces 15 137 13 [1,3,0,11,0,0,6,12,9,10,0,8,5,2] [] Required := by
  refine priced 10003 [(702,p 0xe9cb50c5a49a239482c518828c2),(351,p 0xe98b50b5a499e314824418820c2),(526,p 0xb5ac79629481c318818c2),(175,p 0x1a294a)] ?_
  decide +kernel

theorem step22697 : Forces 15 137 13 [1,3,0,11,0,0,6,0,9,10,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step12474 : Forces 15 137 12 [1,3,0,11,0,0,6,0,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step22692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22693⟩, True.intro⟩, step22694⟩, step22695⟩, True.intro⟩, step22696⟩, True.intro⟩, True.intro⟩, step22697⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12475 : Forces 15 137 12 [1,3,0,0,11,0,6,0,9,10,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0x74e5a862d254a41c990628f2c518828c2),(477,p 0x5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step22698 : Forces 15 137 13 [1,3,0,0,0,11,6,0,9,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x74b5a85ad254941c420c3cd24418820c2),(2,p 0x2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step22699 : Forces 15 137 13 [1,3,12,0,0,11,6,0,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step36653 : Forces 15 137 15 [1,3,0,12,0,11,6,0,9,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step36654 : Forces 15 137 15 [1,3,14,12,0,11,6,0,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step41158 : Forces 15 137 17 [1,3,0,12,14,11,6,0,9,10,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4b948389418420a34518828c2),(2,p 0x74b5a85ad254941c420c24418820c2),(2,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step41159 : Forces 15 137 17 [1,3,16,12,14,11,6,0,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step41160 : Forces 15 137 17 [1,3,0,12,14,11,6,16,9,10,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step41161 : Forces 15 137 17 [1,3,0,12,14,11,6,0,9,10,16,8,5,2] [] Required := by
  refine collision 4 7 10 14 31 ?_
  decide +kernel

theorem step39378 : Forces 15 137 16 [1,3,0,12,14,11,6,0,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step41158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41159⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41160⟩, True.intro⟩, True.intro⟩, step41161⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36655 : Forces 15 137 15 [1,3,0,12,14,11,6,0,9,10,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39378
  decide +kernel

theorem step36656 : Forces 15 137 15 [1,3,0,12,0,11,6,14,9,10,0,8,5,2] [] Required := by
  refine priced 9999 [(1333,p 0x3a62d42d691e314824418820c2),(667,p 0xb5ac294a1c318818c2),(2667,p 0x294a)] ?_
  decide +kernel

theorem step36657 : Forces 15 137 15 [1,3,0,12,0,11,6,0,9,10,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step31451 : Forces 15 137 14 [1,3,0,12,0,11,6,0,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step36653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36654⟩, True.intro⟩, step36655⟩, True.intro⟩, True.intro⟩, step36656⟩, True.intro⟩, True.intro⟩, step36657⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22700 : Forces 15 137 13 [1,3,0,12,0,11,6,0,9,10,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31451
  decide +kernel

theorem step22701 : Forces 15 137 13 [1,3,0,0,12,11,6,0,9,10,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0x3a72d431692a520e250610828f2c518828c2),(477,p 0xb5ac99083891c318818c2)] ?_
  decide +kernel

theorem step22702 : Forces 15 137 13 [1,3,0,0,0,11,6,12,9,10,0,8,5,2] [] Required := by
  refine priced 9996 [(175,p 0xe9cb50e5a462d04d134618830c2),(702,p 0x74e5a85ad244f24418820c2),(1228,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step22703 : Forces 15 137 13 [1,3,0,0,0,11,6,0,9,10,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step12476 : Forces 15 137 12 [1,3,0,0,0,11,6,0,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step22698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22699⟩, step22700⟩, step22701⟩, True.intro⟩, True.intro⟩, step22702⟩, True.intro⟩, True.intro⟩, step22703⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12477 : Forces 15 137 12 [1,3,0,0,0,0,6,11,9,10,0,8,5,2] [] Required := by
  refine priced 33 [(2,p 0x74e5a872d22d6816b3954d12c518828c2),(4,p 0x16b58f2cb1c318818c2),(1,p 0x16b58d2c91c318818c2)] ?_
  decide +kernel

theorem step12478 : Forces 15 137 12 [1,3,0,0,0,0,6,0,9,10,11,8,5,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step5472 : Forces 15 137 11 [1,3,0,0,0,0,6,0,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step12472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12473⟩, step12474⟩, step12475⟩, step12476⟩, True.intro⟩, step12477⟩, True.intro⟩, True.intro⟩, step12478⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5473 : Forces 15 137 11 [1,3,0,0,0,0,6,0,9,0,10,8,5,2] [] Required := by
  refine priced 10000 [(278,p 0x74e524a94839344f2c518828c2),(833,p 0x64b52499283913cd24418820c2),(833,p 0x5ca524992838f34b1c318818c2)] ?_
  decide +kernel

theorem step2433 : Forces 15 137 10 [1,3,0,0,0,0,6,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step5466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5467⟩, step5468⟩, step5469⟩, step5470⟩, True.intro⟩, step5471⟩, True.intro⟩, step5472⟩, step5473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2434 : Forces 15 137 10 [1,3,0,0,0,0,6,0,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(476,p 0x1d396a32a94839544f2c518828c2),(476,p 0x1d396a32a94839344f2c518828c2),(477,p 0x2d6b2a890838f2c91c318818c2)] ?_
  decide +kernel

theorem step2435 : Forces 15 137 10 [1,3,0,0,0,0,6,0,0,0,9,8,5,2] [] Required := by
  refine priced 10002 [(93,p 0xebac9683934d12c518828c2),(78,p 0xebab9683934d12c518828c2),(93,p 0xebab96839344f2c518828c2),(170,p 0xeaea9283913cf2c518828c2),(62,p 0xeaea9283913cd2c418820c2),(171,p 0xeae99283913cd2c418820c2),(279,p 0xcaa99283913cd2c418820c2),(232,p 0xcaa99283913cb24418820c2),(372,p 0xbaa99283913cb1c318818c2)] ?_
  decide +kernel

theorem step1488 : Forces 15 137 9 [1,3,0,0,0,0,6,0,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step2427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2428⟩, step2429⟩, step2430⟩, step2431⟩, True.intro⟩, step2432⟩, step2433⟩, step2434⟩, step2435⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1489 : Forces 15 137 9 [1,3,0,0,0,0,0,6,0,0,0,0,5,2] [8] Required := by
  refine priced 58 [(4,p 0xebaeb25a5055344f34518828c2),(2,p 0xebabae52504d13cd24418820c2),(2,p 0xeaeaaa4a5044f3491c318818c2)] ?_
  decide +kernel

theorem step1490 : Forces 15 137 9 [1,3,8,0,0,0,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x75d7572d282a9a268c41852082902),(1,p 0x7595d525282289a58841842082102),(1,p 0x65755325281e6962108),(2,p 0x6575494a479a294a)] ?_
  decide +kernel

theorem step2436 : Forces 15 137 10 [1,3,0,8,0,0,0,6,0,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x75d7592d282a9a2394834518828c2),(2,p 0x75d5d729282689e314824418820c2),(2,p 0x1d5d55494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step2437 : Forces 15 137 10 [1,3,9,8,0,0,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 10001 [(98,p 0x3aebae9694175531ca40e51862883142),(20,p 0x3aebae9694154d31ca40e51862883142),(98,p 0x3aebad9694154d31ca40e51862883142),(19,p 0x3aebad9694154d118a40c51862883142),(196,p 0x3aebab9694154d118a40c51852882942),(157,p 0x3aebab9494154d118a40c51852882942),(373,p 0xebabae52504d13c52902946),(215,p 0x1d6575494a089e314a),(275,p 0x1d5d75494a089e314a),(39,p 0x6d75494a479a294a),(118,p 0x6575494a479a294a)] ?_
  decide +kernel

theorem step2438 : Forces 15 137 10 [1,3,0,8,9,0,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 10003 [(190,p 0x3aebac9694154c9314418834618830c2),(316,p 0x3aebac9694154c8314398834518828c2),(380,p 0x3aebab9694154c831439882c518828c2),(127,p 0x3aeaea94941344731431882c518828c2),(126,p 0x318c2a4a52),(570,p 0xc6304a52)] ?_
  decide +kernel

end Pure15L137
