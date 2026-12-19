import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5378 : Forces 15 137 11 [1,3,0,0,0,0,6,0,8,0,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d74c524b94839344f34518828c2),(2,p 0x1d5cb524a9283913cd24418820c2),(2,p 0x1754a524990838f3491c318818c2)] ?_
  decide +kernel

theorem step5379 : Forces 15 137 11 [1,3,10,0,0,0,6,0,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 13 14 ?_
  decide +kernel

theorem step12269 : Forces 15 137 12 [1,3,0,10,0,0,6,0,8,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c9a2394834518828c2),(2,p 0xeae5a9254941c89e314824418820c2),(2,p 0x2ea94a49321071e314a1c318818c2)] ?_
  decide +kernel

theorem step12270 : Forces 15 137 12 [1,3,11,10,0,0,6,0,8,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step12271 : Forces 15 137 12 [1,3,0,10,11,0,6,0,8,0,0,9,5,2] [] Required := by
  refine priced 10000 [(741,p 0x75d31492a520e4c831439882c518828c2),(370,p 0x7592d492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step22462 : Forces 15 137 13 [1,3,0,10,0,11,6,0,8,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step22463 : Forces 15 137 13 [1,3,12,10,0,11,6,0,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step22464 : Forces 15 137 13 [1,3,0,10,12,11,6,0,8,0,0,9,5,2] [] Required := by
  refine priced 10000 [(556,p 0x1d74c524a948389418420a2c518828c2),(555,p 0x1d6cb524a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step22465 : Forces 15 137 13 [1,3,0,10,0,11,6,12,8,0,0,9,5,2] [] Required := by
  refine priced 13 [(1,p 0x1d64b524529029472239482c418820c2),(1,p 0xeae5a9229481e314824418820c2)] ?_
  decide +kernel

theorem step31360 : Forces 15 137 14 [1,3,0,10,0,11,6,0,8,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step31361 : Forces 15 137 14 [1,3,13,10,0,11,6,0,8,12,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step39315 : Forces 15 137 16 [1,3,0,10,13,11,6,0,8,12,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4b948389418420a34518828c2),(2,p 0x74b5a85ad254941c420c24418820c2),(2,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step39316 : Forces 15 137 16 [1,3,15,10,13,11,6,0,8,12,0,9,5,2] [] Required := by
  refine priced 10000 [(1000,p 0xe9cb50c5a4a948389418420a),(1000,p 0x4210)] ?_
  decide +kernel

theorem step39317 : Forces 15 137 16 [1,3,0,10,13,11,6,15,8,12,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step39318 : Forces 15 137 16 [1,3,0,10,13,11,6,0,8,12,15,9,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step36591 : Forces 15 137 15 [1,3,0,10,13,11,6,0,8,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step39315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39316⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39317⟩, True.intro⟩, True.intro⟩, step39318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31362 : Forces 15 137 14 [1,3,0,10,13,11,6,0,8,12,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step36591
  decide +kernel

theorem step31363 : Forces 15 137 14 [1,3,0,10,0,11,6,13,8,12,0,9,5,2] [] Required := by
  refine priced 9996 [(208,p 0x74e5a86ad22d6826414834618830c2),(625,p 0x3a62d42d691e394824418820c2),(625,p 0x1d2d6a1e314824418820c2)] ?_
  decide +kernel

theorem step31364 : Forces 15 137 14 [1,3,0,10,0,11,6,0,8,12,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step22466 : Forces 15 137 13 [1,3,0,10,0,11,6,0,8,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step31360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31361⟩, True.intro⟩, step31362⟩, True.intro⟩, True.intro⟩, step31363⟩, True.intro⟩, True.intro⟩, step31364⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22467 : Forces 15 137 13 [1,3,0,10,0,11,6,0,8,0,12,9,5,2] [] Required := by
  refine priced 10003 [(556,p 0x1d2d492a4a0e25061e394824418820c2),(1111,p 0x192d49264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step12272 : Forces 15 137 12 [1,3,0,10,0,11,6,0,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step22462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22463⟩, True.intro⟩, step22464⟩, True.intro⟩, True.intro⟩, step22465⟩, True.intro⟩, step22466⟩, step22467⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22468 : Forces 15 137 13 [1,3,0,10,0,0,6,11,8,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a40a51c9a2394834518828c2),(2,p 0x3ab96a48a52089e314824418820c2),(2,p 0x5d529491e314a1c318818c2)] ?_
  decide +kernel

theorem step22469 : Forces 15 137 13 [1,3,12,10,0,0,6,11,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step22470 : Forces 15 137 13 [1,3,0,10,12,0,6,11,8,0,0,9,5,2] [] Required := by
  refine priced 10000 [(556,p 0x3ae98a48a520528e4c831439882c518828c2),(555,p 0x3ad96a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step22471 : Forces 15 137 13 [1,3,0,10,0,12,6,11,8,0,0,9,5,2] [] Required := by
  refine priced 13 [(1,p 0x1d64b524529029472239482c418820c2),(1,p 0xeae5a9229481e314824418820c2)] ?_
  decide +kernel

theorem step22472 : Forces 15 137 13 [1,3,0,10,0,0,6,11,8,12,0,9,5,2] [] Required := by
  refine priced 10003 [(702,p 0xe9cb50c5a49a239482c518828c2),(351,p 0xe98b50b5a499e314824418820c2),(526,p 0xb5ac79629481c318818c2),(175,p 0x1a294a)] ?_
  decide +kernel

theorem step22473 : Forces 15 137 13 [1,3,0,10,0,0,6,11,8,0,12,9,5,2] [] Required := by
  refine priced 3 [(1,p 0x5ca52479a29481c318818c2)] ?_
  decide +kernel

theorem step12273 : Forces 15 137 12 [1,3,0,10,0,0,6,11,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step22468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22469⟩, True.intro⟩, step22470⟩, step22471⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22472⟩, step22473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22474 : Forces 15 137 13 [1,3,0,10,0,0,6,0,8,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c9a2394834518828c2),(2,p 0x74b5a85ad254941c89e314824418820c2),(2,p 0x16b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step22475 : Forces 15 137 13 [1,3,12,10,0,0,6,0,8,11,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step22476 : Forces 15 137 13 [1,3,0,10,12,0,6,0,8,11,0,9,5,2] [] Required := by
  refine priced 9999 [(952,p 0x3a72d431692a520e4c831439882c518828c2),(477,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step31365 : Forces 15 137 14 [1,3,0,10,0,12,6,0,8,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step31366 : Forces 15 137 14 [1,3,13,10,0,12,6,0,8,11,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step39319 : Forces 15 137 16 [1,3,0,10,13,12,6,0,8,11,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4b948389418420a34518828c2),(2,p 0x74b5a85ad254941c420c24418820c2),(2,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step39320 : Forces 15 137 16 [1,3,15,10,13,12,6,0,8,11,0,9,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step39321 : Forces 15 137 16 [1,3,0,10,13,12,6,15,8,11,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step39322 : Forces 15 137 16 [1,3,0,10,13,12,6,0,8,11,15,9,5,2] [] Required := by
  refine collision 4 7 10 14 31 ?_
  decide +kernel

theorem step36592 : Forces 15 137 15 [1,3,0,10,13,12,6,0,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step39319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39321⟩, True.intro⟩, True.intro⟩, step39322⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31367 : Forces 15 137 14 [1,3,0,10,13,12,6,0,8,11,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step36592
  decide +kernel

theorem step31368 : Forces 15 137 14 [1,3,0,10,0,12,6,13,8,11,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step31369 : Forces 15 137 14 [1,3,0,10,0,12,6,0,8,11,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step22477 : Forces 15 137 13 [1,3,0,10,0,12,6,0,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step31365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31366⟩, True.intro⟩, step31367⟩, True.intro⟩, True.intro⟩, step31368⟩, True.intro⟩, True.intro⟩, step31369⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31370 : Forces 15 137 14 [1,3,0,10,0,0,6,12,8,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a09a2394834518828c2),(2,p 0xe96b50b5a489e314824418820c2),(2,p 0x2d6b1e314a1c318818c2)] ?_
  decide +kernel

theorem step31371 : Forces 15 137 14 [1,3,13,10,0,0,6,12,8,11,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step31372 : Forces 15 137 14 [1,3,0,10,13,0,6,12,8,11,0,9,5,2] [] Required := by
  refine priced 9999 [(952,p 0x74e5a862d24c831439882c518828c2),(477,p 0x2d6b1e318a1c318818c2)] ?_
  decide +kernel

theorem step31373 : Forces 15 137 14 [1,3,0,10,0,13,6,12,8,11,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step31374 : Forces 15 137 14 [1,3,0,10,0,0,6,12,8,11,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step22478 : Forces 15 137 13 [1,3,0,10,0,0,6,12,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step31370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31371⟩, True.intro⟩, step31372⟩, step31373⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31374⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22479 : Forces 15 137 13 [1,3,0,10,0,0,6,0,8,11,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step12274 : Forces 15 137 12 [1,3,0,10,0,0,6,0,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step22474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22475⟩, True.intro⟩, step22476⟩, step22477⟩, True.intro⟩, step22478⟩, True.intro⟩, True.intro⟩, step22479⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12275 : Forces 15 137 12 [1,3,0,10,0,0,6,0,8,0,11,9,5,2] [] Required := by
  refine priced 10004 [(556,p 0x3a6a925ca41c9a239482c518828c2),(833,p 0x2e5a924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step5380 : Forces 15 137 11 [1,3,0,10,0,0,6,0,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step12269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12270⟩, True.intro⟩, step12271⟩, step12272⟩, True.intro⟩, step12273⟩, True.intro⟩, step12274⟩, step12275⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12276 : Forces 15 137 12 [1,3,0,0,10,0,6,0,8,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c990628f34518828c2),(2,p 0xeae5a9254941c88e628d24418820c2),(2,p 0xbaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step12277 : Forces 15 137 12 [1,3,11,0,10,0,6,0,8,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step12278 : Forces 15 137 12 [1,3,0,11,10,0,6,0,8,0,0,9,5,2] [] Required := by
  refine priced 10000 [(741,p 0x75d31492a520e4c831439882c518828c2),(370,p 0x7592d492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step22480 : Forces 15 137 13 [1,3,0,0,10,11,6,0,8,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250610828f34518828c2),(2,p 0x3ab96a495250710830d24418820c2),(2,p 0x1754a52499083891c318818c2)] ?_
  decide +kernel

theorem step22481 : Forces 15 137 13 [1,3,12,0,10,11,6,0,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step22482 : Forces 15 137 13 [1,3,0,12,10,11,6,0,8,0,0,9,5,2] [] Required := by
  refine priced 10000 [(556,p 0x1d74c524a948389418420a2c518828c2),(555,p 0x1d6cb524a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step22483 : Forces 15 137 13 [1,3,0,0,10,11,6,12,8,0,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0xeb25a92294814a38f24418820c2),(1,p 0x32a94a48b1c318818c2)] ?_
  decide +kernel

theorem step31375 : Forces 15 137 14 [1,3,0,0,10,11,6,0,8,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250610828f34518828c2),(2,p 0x1d2d6a16b495250710830d24418820c2),(2,p 0xb5ac99083891c318818c2)] ?_
  decide +kernel

theorem step31376 : Forces 15 137 14 [1,3,13,0,10,11,6,0,8,12,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step31377 : Forces 15 137 14 [1,3,0,13,10,11,6,0,8,12,0,9,5,2] [] Required := by
  refine priced 9999 [(952,p 0xe9cb50c5a4a948389418420a2c518828c2),(477,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step31378 : Forces 15 137 14 [1,3,0,0,10,11,6,13,8,12,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step31379 : Forces 15 137 14 [1,3,0,0,10,11,6,0,8,12,13,9,5,2] [] Required := by
  refine collision 4 7 10 13 27 ?_
  decide +kernel

theorem step22484 : Forces 15 137 13 [1,3,0,0,10,11,6,0,8,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step31375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31376⟩, step31377⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31378⟩, True.intro⟩, True.intro⟩, step31379⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22485 : Forces 15 137 13 [1,3,0,0,10,11,6,0,8,0,12,9,5,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step12279 : Forces 15 137 12 [1,3,0,0,10,11,6,0,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step22480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22481⟩, step22482⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22483⟩, True.intro⟩, step22484⟩, step22485⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12280 : Forces 15 137 12 [1,3,0,0,10,0,6,11,8,0,0,9,5,2] [] Required := by
  refine priced 10003 [(667,p 0x75d314916a40a51c990628f2c518828c2),(1333,p 0x1954a52478c628b1c318818c2)] ?_
  decide +kernel

theorem step22486 : Forces 15 137 13 [1,3,0,0,10,0,6,0,8,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c990628f34518828c2),(2,p 0x74b5a85ad254941c88e628d24418820c2),(2,p 0x5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step22487 : Forces 15 137 13 [1,3,12,0,10,0,6,0,8,11,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step22488 : Forces 15 137 13 [1,3,0,12,10,0,6,0,8,11,0,9,5,2] [] Required := by
  refine priced 9999 [(952,p 0x3a72d431692a520e4c831439882c518828c2),(477,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step31380 : Forces 15 137 14 [1,3,0,0,10,12,6,0,8,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250610828f34518828c2),(2,p 0x1d2d6a16b495250710830d24418820c2),(2,p 0xb5ac99083891c318818c2)] ?_
  decide +kernel

theorem step31381 : Forces 15 137 14 [1,3,13,0,10,12,6,0,8,11,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step31382 : Forces 15 137 14 [1,3,0,13,10,12,6,0,8,11,0,9,5,2] [] Required := by
  refine priced 9999 [(952,p 0xe9cb50c5a4a948389418420a2c518828c2),(477,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step31383 : Forces 15 137 14 [1,3,0,0,10,12,6,13,8,11,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step31384 : Forces 15 137 14 [1,3,0,0,10,12,6,0,8,11,13,9,5,2] [] Required := by
  refine collision 4 6 10 12 22 ?_
  decide +kernel

theorem step22489 : Forces 15 137 13 [1,3,0,0,10,12,6,0,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step31380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31381⟩, step31382⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31383⟩, True.intro⟩, True.intro⟩, step31384⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22490 : Forces 15 137 13 [1,3,0,0,10,0,6,12,8,11,0,9,5,2] [] Required := by
  refine priced 10002 [(222,p 0x1d396a1ab48b5a0a92628f2c518828c2),(667,p 0xe9cb50c5a4990628f2c518828c2),(444,p 0xb5ac78c628b1c318818c2),(223,p 0x2d6b0c63091c318818c2)] ?_
  decide +kernel

theorem step22491 : Forces 15 137 13 [1,3,0,0,10,0,6,0,8,11,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step12281 : Forces 15 137 12 [1,3,0,0,10,0,6,0,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step22486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22487⟩, step22488⟩, True.intro⟩, step22489⟩, True.intro⟩, step22490⟩, True.intro⟩, True.intro⟩, step22491⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12282 : Forces 15 137 12 [1,3,0,0,10,0,6,0,8,0,11,9,5,2] [] Required := by
  refine priced 9998 [(263,p 0x3a62925ca41c992628f2c518828c2),(526,p 0x3a629254941c990628f2c518828c2),(264,p 0x2e52924c941c78e628b24318818c2),(263,p 0x2e52924c941c78c628b24318818c2),(263,p 0x2e52924c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step5381 : Forces 15 137 11 [1,3,0,0,10,0,6,0,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step12276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12277⟩, step12278⟩, True.intro⟩, step12279⟩, True.intro⟩, step12280⟩, True.intro⟩, step12281⟩, step12282⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5382 : Forces 15 137 11 [1,3,0,0,0,10,6,0,8,0,0,9,5,2] [] Required := by
  refine collision 5 7 11 14 16 ?_
  decide +kernel

theorem step5383 : Forces 15 137 11 [1,3,0,0,0,0,6,10,8,0,0,9,5,2] [] Required := by
  refine collision 6 8 11 14 16 ?_
  decide +kernel

theorem step12283 : Forces 15 137 12 [1,3,0,0,0,0,6,0,8,10,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4b94839344f34518828c2),(2,p 0xe96b50b5a4a9283913cd24418820c2),(2,p 0xb5ac990838f3491c318818c2)] ?_
  decide +kernel

theorem step12284 : Forces 15 137 12 [1,3,11,0,0,0,6,0,8,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step22492 : Forces 15 137 13 [1,3,0,11,0,0,6,0,8,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c9a2394834518828c2),(2,p 0x74b5a85ad254941c89e314824418820c2),(2,p 0x16b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step22493 : Forces 15 137 13 [1,3,12,11,0,0,6,0,8,10,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step22494 : Forces 15 137 13 [1,3,0,11,12,0,6,0,8,10,0,9,5,2] [] Required := by
  refine priced 9999 [(952,p 0x3a72d431692a520e4c831439882c518828c2),(477,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step22495 : Forces 15 137 13 [1,3,0,11,0,12,6,0,8,10,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step22496 : Forces 15 137 13 [1,3,0,11,0,0,6,12,8,10,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step22497 : Forces 15 137 13 [1,3,0,11,0,0,6,0,8,10,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step12285 : Forces 15 137 12 [1,3,0,11,0,0,6,0,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step22492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22493⟩, True.intro⟩, step22494⟩, step22495⟩, True.intro⟩, step22496⟩, True.intro⟩, True.intro⟩, step22497⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22498 : Forces 15 137 13 [1,3,0,0,11,0,6,0,8,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c990628f34518828c2),(2,p 0x74b5a85ad254941c88e628d24418820c2),(2,p 0x5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step22499 : Forces 15 137 13 [1,3,12,0,11,0,6,0,8,10,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step22500 : Forces 15 137 13 [1,3,0,12,11,0,6,0,8,10,0,9,5,2] [] Required := by
  refine priced 9999 [(952,p 0x3a72d431692a520e4c831439882c518828c2),(477,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step22501 : Forces 15 137 13 [1,3,0,0,11,12,6,0,8,10,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step22502 : Forces 15 137 13 [1,3,0,0,11,0,6,12,8,10,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step22503 : Forces 15 137 13 [1,3,0,0,11,0,6,0,8,10,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step12286 : Forces 15 137 12 [1,3,0,0,11,0,6,0,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step22498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22499⟩, step22500⟩, True.intro⟩, step22501⟩, True.intro⟩, step22502⟩, True.intro⟩, True.intro⟩, step22503⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22504 : Forces 15 137 13 [1,3,0,0,0,11,6,0,8,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x74b5a85ad254941c420c3cd24418820c2),(2,p 0x2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step22505 : Forces 15 137 13 [1,3,12,0,0,11,6,0,8,10,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step31385 : Forces 15 137 14 [1,3,0,12,0,11,6,0,8,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step31386 : Forces 15 137 14 [1,3,13,12,0,11,6,0,8,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step39323 : Forces 15 137 16 [1,3,0,12,13,11,6,0,8,10,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4b948389418420a34518828c2),(2,p 0x74b5a85ad254941c420c24418820c2),(2,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step39324 : Forces 15 137 16 [1,3,15,12,13,11,6,0,8,10,0,9,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step39325 : Forces 15 137 16 [1,3,0,12,13,11,6,15,8,10,0,9,5,2] [] Required := by
  refine priced 9999 [(952,p 0x74e5a862d22c518828c2),(477,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step39326 : Forces 15 137 16 [1,3,0,12,13,11,6,0,8,10,15,9,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step36593 : Forces 15 137 15 [1,3,0,12,13,11,6,0,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step39323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39324⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39325⟩, True.intro⟩, True.intro⟩, step39326⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31387 : Forces 15 137 14 [1,3,0,12,13,11,6,0,8,10,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step36593
  decide +kernel

theorem step31388 : Forces 15 137 14 [1,3,0,12,0,11,6,13,8,10,0,9,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b58529418c6)] ?_
  decide +kernel

theorem step31389 : Forces 15 137 14 [1,3,0,12,0,11,6,0,8,10,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step22506 : Forces 15 137 13 [1,3,0,12,0,11,6,0,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step31385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31386⟩, True.intro⟩, step31387⟩, True.intro⟩, True.intro⟩, step31388⟩, True.intro⟩, True.intro⟩, step31389⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31390 : Forces 15 137 14 [1,3,0,0,12,11,6,0,8,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250610828f34518828c2),(2,p 0x1d2d6a16b495250710830d24418820c2),(2,p 0xb5ac99083891c318818c2)] ?_
  decide +kernel

theorem step31391 : Forces 15 137 14 [1,3,13,0,12,11,6,0,8,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step39327 : Forces 15 137 16 [1,3,0,13,12,11,6,0,8,10,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4b948389418420a34518828c2),(2,p 0x74b5a85ad254941c420c24418820c2),(2,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step39328 : Forces 15 137 16 [1,3,15,13,12,11,6,0,8,10,0,9,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step39329 : Forces 15 137 16 [1,3,0,13,12,11,6,15,8,10,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step39330 : Forces 15 137 16 [1,3,0,13,12,11,6,0,8,10,15,9,5,2] [] Required := by
  refine collision 4 7 10 13 29 ?_
  decide +kernel

theorem step36594 : Forces 15 137 15 [1,3,0,13,12,11,6,0,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step39327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39328⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39329⟩, True.intro⟩, True.intro⟩, step39330⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31392 : Forces 15 137 14 [1,3,0,13,12,11,6,0,8,10,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step36594
  decide +kernel

theorem step31393 : Forces 15 137 14 [1,3,0,0,12,11,6,13,8,10,0,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b40f34518828c2),(2,p 0x1d2d6a16b48d24418820c2),(2,p 0x16b5891c318818c2)] ?_
  decide +kernel

theorem step31394 : Forces 15 137 14 [1,3,0,0,12,11,6,0,8,10,13,9,5,2] [] Required := by
  refine collision 4 7 10 14 29 ?_
  decide +kernel

theorem step22507 : Forces 15 137 13 [1,3,0,0,12,11,6,0,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step31390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31391⟩, step31392⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31393⟩, True.intro⟩, True.intro⟩, step31394⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22508 : Forces 15 137 13 [1,3,0,0,0,11,6,12,8,10,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step22509 : Forces 15 137 13 [1,3,0,0,0,11,6,0,8,10,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step12287 : Forces 15 137 12 [1,3,0,0,0,11,6,0,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step22504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22505⟩, step22506⟩, step22507⟩, True.intro⟩, True.intro⟩, step22508⟩, True.intro⟩, True.intro⟩, step22509⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12288 : Forces 15 137 12 [1,3,0,0,0,0,6,11,8,10,0,9,5,2] [] Required := by
  refine priced 33 [(2,p 0x74e5a872d22d6816b3954d12c518828c2),(4,p 0x16b58f2cb1c318818c2),(1,p 0x16b58d2c91c318818c2)] ?_
  decide +kernel

theorem step12289 : Forces 15 137 12 [1,3,0,0,0,0,6,0,8,10,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xb94839344f34518828c2),(2,p 0xa9283913cd24418820c2),(2,p 0x990838f3491c318818c2)] ?_
  decide +kernel

theorem step5384 : Forces 15 137 11 [1,3,0,0,0,0,6,0,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step12283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12284⟩, step12285⟩, step12286⟩, step12287⟩, True.intro⟩, step12288⟩, True.intro⟩, True.intro⟩, step12289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5385 : Forces 15 137 11 [1,3,0,0,0,0,6,0,8,0,10,9,5,2] [] Required := by
  refine priced 10000 [(278,p 0x74e524a94839344f2c518828c2),(833,p 0x64b52499283913cd24418820c2),(833,p 0x5ca524992838f34b1c318818c2)] ?_
  decide +kernel

theorem step2408 : Forces 15 137 10 [1,3,0,0,0,0,6,0,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step5378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5379⟩, step5380⟩, step5381⟩, step5382⟩, True.intro⟩, step5383⟩, True.intro⟩, step5384⟩, step5385⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2409 : Forces 15 137 10 [1,3,0,0,0,0,6,0,0,8,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x75d396a32b94839344f34518828c2),(2,p 0x75d2d6a2ea9283913cd24418820c2),(2,p 0x1d2d6b2a990838f3491c318818c2)] ?_
  decide +kernel

end Pure15L137
