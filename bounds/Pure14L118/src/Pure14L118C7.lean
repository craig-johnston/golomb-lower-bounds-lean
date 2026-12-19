import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2332 : Forces 14 118 8 [1,2,0,0,0,0,0,0,5,0,6,0,4] [7] Required := by
  refine priced 58 [(4,p 0x6cd62cd9aa49755344f34518828c2),(2,p 0x6cd62cd94a4954d13cd24418820c2),(2,p 0x1b358b14a51344f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step2333 : Forces 14 118 8 [1,2,7,0,0,0,0,0,5,0,6,0,4] [] Required := by
  refine priced 10000 [(374,p 0x366b166cd524baa9a278c41852082902),(442,p 0x366b166cb524aa689e68a41852082902),(170,p 0x366b165cb5249a689a58841842082102),(136,p 0xd9ac5972d492689e6922106),(783,p 0xd9ac58b5289a279a2108)] ?_
  decide +kernel

theorem step2334 : Forces 14 118 8 [1,2,0,7,0,0,0,0,5,0,6,0,4] [] Required := by
  refine priced 10002 [(698,p 0x366b166cd524baa9a2394834518828c2),(116,p 0x366b166cd524baa99e39482c518820c2),(349,p 0x366b165ca5249a689a314824418820c2),(232,p 0xd63089e318c),(117,p 0xd630318c)] ?_
  decide +kernel

theorem step2335 : Forces 14 118 8 [1,2,0,0,7,0,0,0,5,0,6,0,4] [] Required := by
  refine priced 10000 [(395,p 0x366b166cd524baa992628f34618828c2),(131,p 0x366b166cd524baa992628f2c518828c2),(263,p 0x366b166cd524ba6990628d2c518828c2),(264,p 0x366b165ca5249a678e628b24418818c2),(263,p 0x366b165ca5249a278c628b1c318818c2)] ?_
  decide +kernel

theorem step2336 : Forces 14 118 8 [1,2,0,0,0,7,0,0,5,0,6,0,4] [] Required := by
  refine priced 10000 [(464,p 0x366b166cd524baa49cc4cf34618830c2),(506,p 0x366b166cc524aa649cc3cd24418820c2),(85,p 0x366b1664b524aa649cc3cd24418820c2),(42,p 0x366b165ca5249a239cc34b24418820c2),(211,p 0xd9ac58a5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step2337 : Forces 14 118 8 [1,2,0,0,0,0,7,0,5,0,6,0,4] [] Required := by
  refine priced 10001 [(556,p 0x366b166cd524b94839344f2c518828c2),(185,p 0x366b166cd524a92839344f2c518828c2),(370,p 0x366b1664b52499283913cd24418820c2),(370,p 0xd9ac58a528990838f3491c318818c2)] ?_
  decide +kernel

theorem step2338 : Forces 14 118 8 [1,2,0,0,0,0,0,7,5,0,6,0,4] [] Required := by
  refine priced 10001 [(283,p 0x366b166cd5246a905d54d134618830c2),(202,p 0x366b166cd5246a905534d134618830c2),(121,p 0x366b166cd5246a905534cf34518828c2),(283,p 0x366b165ca52452904d134b24418820c2),(20,p 0x6cd62c52944cd2c91c318818c2),(404,p 0x6cd62c529444d2c91c318818c2),(41,p 0x1ac6063182108)] ?_
  decide +kernel

theorem step2339 : Forces 14 118 8 [1,2,0,0,0,0,0,0,5,7,6,0,4] [] Required := by
  refine priced 58 [(4,p 0x366b16358a1ac49755344f34518828c2),(2,p 0x1b358b1ac5154d13cd24418820c2),(2,p 0xd9ac59344f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step5445 : Forces 14 118 9 [1,2,0,0,0,0,0,0,5,0,6,7,4] [8] Required := by
  refine priced 58 [(4,p 0xd9aa49755344f34518828c2),(2,p 0xd94a4954d13cd24418820c2),(2,p 0x14a51344f3491c318818c2)] ?_
  decide +kernel

theorem step5446 : Forces 14 118 9 [1,2,8,0,0,0,0,0,5,0,6,7,4] [] Required := by
  refine collision 0 3 11 13 11 ?_
  decide +kernel

theorem step5447 : Forces 14 118 9 [1,2,0,8,0,0,0,0,5,0,6,7,4] [] Required := by
  refine priced 10000 [(909,p 0x6cd524ba69a239482c518828c2),(76,p 0x5ca5249a689a294824418820c2),(227,p 0x5ca5249a279a294824418820c2),(758,p 0x89e318c)] ?_
  decide +kernel

theorem step5448 : Forces 14 118 9 [1,2,0,0,8,0,0,0,5,0,6,7,4] [] Required := by
  refine priced 5002 [(435,p 0x6cd524baa990628f34518828c2),(217,p 0xa5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step12310 : Forces 14 118 10 [1,2,0,0,0,8,0,0,5,0,6,7,4] [9] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step12311 : Forces 14 118 10 [1,2,9,0,0,8,0,0,5,0,6,7,4] [] Required := by
  refine collision 1 3 11 13 11 ?_
  decide +kernel

theorem step12312 : Forces 14 118 10 [1,2,0,9,0,8,0,0,5,0,6,7,4] [] Required := by
  refine priced 10000 [(79,p 0x366a9265524e626394834618830c2),(635,p 0x366a925d324e62239482c518828c2),(238,p 0x325a9255324e61e314824418820c2),(80,p 0x2e5a924d324e61e314824418820c2),(238,p 0x2e5a924d320e61a314824418820c2)] ?_
  decide +kernel

theorem step12313 : Forces 14 118 10 [1,2,0,0,9,8,0,0,5,0,6,7,4] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step12314 : Forces 14 118 10 [1,2,0,0,0,8,9,0,5,0,6,7,4] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step12315 : Forces 14 118 10 [1,2,0,0,0,8,0,9,5,0,6,7,4] [] Required := by
  refine priced 9999 [(465,p 0x366a9231482a49cc4cf34618830c2),(271,p 0x36629229482649cc3cd24418820c2),(349,p 0x325a9229482649cc3cd24418820c2),(155,p 0x294a2239cc3491c318818c2),(78,p 0x39ce2c91c318818c2)] ?_
  decide +kernel

theorem step12316 : Forces 14 118 10 [1,2,0,0,0,8,0,0,5,9,6,7,4] [] Required := by
  refine priced 58 [(4,p 0xbaa49cc44f34518828c2),(2,p 0xaa641cc3cd24418820c2),(2,p 0x9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step5449 : Forces 14 118 9 [1,2,0,0,0,8,0,0,5,0,6,7,4] [] Required := by
  refine splitGap ?_ step12310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12311⟩, step12312⟩, step12313⟩, True.intro⟩, step12314⟩, step12315⟩, True.intro⟩, step12316⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5450 : Forces 14 118 9 [1,2,0,0,0,0,8,0,5,0,6,7,4] [] Required := by
  refine priced 10001 [(556,p 0x6cd524b94839344f2c518828c2),(185,p 0x6cd524a92839344f2c518828c2),(370,p 0x64b52499283913cd24418820c2),(370,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step5451 : Forces 14 118 9 [1,2,0,0,0,0,0,8,5,0,6,7,4] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step5452 : Forces 14 118 9 [1,2,0,0,0,0,0,0,5,8,6,7,4] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step2340 : Forces 14 118 8 [1,2,0,0,0,0,0,0,5,0,6,7,4] [] Required := by
  refine splitGap ?_ step5445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5446⟩, step5447⟩, step5448⟩, step5449⟩, step5450⟩, step5451⟩, True.intro⟩, step5452⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1261 : Forces 14 118 7 [1,2,0,0,0,0,0,0,5,0,6,0,4] [] Required := by
  refine splitGap ?_ step2332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2333⟩, step2334⟩, step2335⟩, step2336⟩, step2337⟩, step2338⟩, True.intro⟩, step2339⟩, True.intro⟩, step2340⟩, True.intro⟩
  decide +kernel

theorem step2341 : Forces 14 118 8 [1,2,0,0,0,0,0,0,5,0,0,6,4] [7] Required := by
  refine priced 58 [(4,p 0x36d9aa49755344f34518828c2),(2,p 0x36d94a4954d13cd24418820c2),(2,p 0xd94a51344f3491c318818c2)] ?_
  decide +kernel

theorem step2342 : Forces 14 118 8 [1,2,7,0,0,0,0,0,5,0,0,6,4] [] Required := by
  refine collision 0 3 11 13 10 ?_
  decide +kernel

theorem step2343 : Forces 14 118 8 [1,2,0,7,0,0,0,0,5,0,0,6,4] [] Required := by
  refine priced 10003 [(625,p 0x1b6cd524baa9a2394834518828c2),(179,p 0x1b6cd524ba699e39482c518828c2),(89,p 0x1b64b524aa699e314824418820c2),(268,p 0x1b5ca5249a689a314824418820c2),(357,p 0xb5ac89e318c)] ?_
  decide +kernel

theorem step2344 : Forces 14 118 8 [1,2,0,0,7,0,0,0,5,0,0,6,4] [] Required := by
  refine priced 41 [(2,p 0x1b6cd524baa992628f34518828c2),(2,p 0x1b6cd524aa6990628d2c518828c2),(1,p 0x6ca5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step5453 : Forces 14 118 9 [1,2,0,0,0,7,0,0,5,0,0,6,4] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa49cc44f34518828c2),(2,p 0x1b6ca524aa641cc3cd24418820c2),(2,p 0x6ca5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step5454 : Forces 14 118 9 [1,2,8,0,0,7,0,0,5,0,0,6,4] [] Required := by
  refine collision 1 3 11 13 10 ?_
  decide +kernel

theorem step5455 : Forces 14 118 9 [1,2,0,8,0,7,0,0,5,0,0,6,4] [] Required := by
  refine priced 33 [(1,p 0xdb66a9265524e626394834618830c2),(1,p 0xdb66a9255324e61e39482c518828c2),(2,p 0xdb25a9255324e61e314824418820c2)] ?_
  decide +kernel

theorem step5456 : Forces 14 118 9 [1,2,0,0,8,7,0,0,5,0,0,6,4] [] Required := by
  refine priced 10000 [(178,p 0xdb66a926d728e612729134618830c2),(533,p 0xdb66a925d524e612728f34618830c2),(89,p 0xdae52924d120e60e728b1c318818c2),(133,p 0xdae52924d11ce60e72891c318818c2),(134,p 0xdae52924cf1ce60e72891c318818c2),(133,p 0x6d729492678e73091c318818c2)] ?_
  decide +kernel

theorem step12317 : Forces 14 118 10 [1,2,0,0,0,7,8,0,5,0,0,6,4] [9] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step12318 : Forces 14 118 10 [1,2,9,0,0,7,8,0,5,0,0,6,4] [] Required := by
  refine priced 2 [(1,p 0xbaa52922108162108),(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step12319 : Forces 14 118 10 [1,2,0,9,0,7,8,0,5,0,0,6,4] [] Required := by
  refine priced 73 [(3,p 0x6db35492e520e250622394834518828c2),(1,p 0x6db31492a4a0e250622394834518828c2),(1,p 0x6db31492a4a0e25061e39482c518828c2),(4,p 0x6d92d492a4a0e25061e314824418820c2),(3,p 0x5ad6)] ?_
  decide +kernel

theorem step12320 : Forces 14 118 10 [1,2,0,0,9,7,8,0,5,0,0,6,4] [] Required := by
  refine priced 10003 [(296,p 0x6db354932520e290612828f34618830c2),(297,p 0x6db35492e520e290612828f34618830c2),(148,p 0x6db35492e520e250610828f34618830c2),(296,p 0x1b5ca52499083891c318818c2),(74,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step12321 : Forces 14 118 10 [1,2,0,0,0,7,8,9,5,0,0,6,4] [] Required := by
  refine priced 9999 [(769,p 0x36d9aa48b520528e4cf2c518828c2),(385,p 0xdaa529234b24418818c2),(384,p 0xdaa52922c91c318818c2),(385,p 0x2108)] ?_
  decide +kernel

theorem step12322 : Forces 14 118 10 [1,2,0,0,0,7,8,0,5,9,0,6,4] [] Required := by
  refine priced 9999 [(800,p 0x6cd5a86ad25ca41c520c44f34518828c2),(133,p 0x6cd5a86ad254941c420c3cd24418820c2),(134,p 0x6cb5a842103491c318818c2),(266,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step12323 : Forces 14 118 10 [1,2,0,0,0,7,8,0,5,0,9,6,4] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step5457 : Forces 14 118 9 [1,2,0,0,0,7,8,0,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step12317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12318⟩, step12319⟩, step12320⟩, True.intro⟩, True.intro⟩, step12321⟩, True.intro⟩, step12322⟩, step12323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5458 : Forces 14 118 9 [1,2,0,0,0,7,0,8,5,0,0,6,4] [] Required := by
  refine priced 9999 [(476,p 0xdb66a9235482a49cc4cf34618830c2),(476,p 0xdb25a9229482649cc3cd24418820c2),(119,p 0xdb25a9229482649cc34d24418820c2),(239,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step5459 : Forces 14 118 9 [1,2,0,0,0,7,0,0,5,8,0,6,4] [] Required := by
  refine priced 9998 [(833,p 0xd9ab50d5a4baa49cc44f34518828c2),(139,p 0xd9ab50d5a4aaa49cc3cb24418820c2),(139,p 0xd5ac9a239cc3491c318818c2),(139,p 0x1ce70e18c4)] ?_
  decide +kernel

theorem step12324 : Forces 14 118 10 [1,2,0,0,0,7,0,0,5,0,8,6,4] [9] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step12325 : Forces 14 118 10 [1,2,9,0,0,7,0,0,5,0,8,6,4] [] Required := by
  refine priced 10 [(1,p 0x366a9255324e61e68a41852082102),(1,p 0x14a5111ce7162108),(1,p 0x111ce7162108),(1,p 0x44739c294a)] ?_
  decide +kernel

theorem step43104 : Forces 14 118 12 [1,2,0,9,0,7,0,0,5,0,8,6,4] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step43105 : Forces 14 118 12 [1,2,11,9,0,7,0,0,5,0,8,6,4] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step43106 : Forces 14 118 12 [1,2,0,9,11,7,0,0,5,0,8,6,4] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step43107 : Forces 14 118 12 [1,2,0,9,0,7,11,0,5,0,8,6,4] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step82378 : Forces 14 118 13 [1,2,0,9,0,7,0,11,5,0,8,6,4] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step82379 : Forces 14 118 13 [1,2,12,9,0,7,0,11,5,0,8,6,4] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step82380 : Forces 14 118 13 [1,2,0,9,12,7,0,11,5,0,8,6,4] [] Required := by
  refine priced 42 [(1,p 0xd9aa48d520a92730939441c834618830c2),(1,p 0xd9aa48b520a92730939439c834618830c2),(2,p 0xd9aa48a520992730839439c82c518828c2),(1,p 0x39ce)] ?_
  decide +kernel

theorem step82381 : Forces 14 118 13 [1,2,0,9,0,7,12,11,5,0,8,6,4] [] Required := by
  refine priced 10003 [(417,p 0x6cd5246290294726394834618830c2),(833,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step82382 : Forces 14 118 13 [1,2,0,9,0,7,0,11,5,12,8,6,4] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step43108 : Forces 14 118 12 [1,2,0,9,0,7,0,11,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step82378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82379⟩, True.intro⟩, step82380⟩, True.intro⟩, step82381⟩, True.intro⟩, True.intro⟩, step82382⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43109 : Forces 14 118 12 [1,2,0,9,0,7,0,0,5,11,8,6,4] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step22698 : Forces 14 118 11 [1,2,0,9,0,7,0,0,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step43104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43105⟩, True.intro⟩, step43106⟩, True.intro⟩, step43107⟩, step43108⟩, True.intro⟩, step43109⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12326 : Forces 14 118 10 [1,2,0,9,0,7,0,0,5,0,8,6,4] [] Required := by
  refine advance 11 13 ?_ step22698
  decide +kernel

theorem step12327 : Forces 14 118 10 [1,2,0,0,9,7,0,0,5,0,8,6,4] [] Required := by
  refine priced 10003 [(741,p 0x366a9265524e612728f34618830c2),(370,p 0x2e52924d11ce60e72891c318818c2),(370,p 0x39ce)] ?_
  decide +kernel

theorem step43110 : Forces 14 118 12 [1,2,0,0,0,7,9,0,5,0,8,6,4] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step43111 : Forces 14 118 12 [1,2,11,0,0,7,9,0,5,0,8,6,4] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step43112 : Forces 14 118 12 [1,2,0,11,0,7,9,0,5,0,8,6,4] [] Required := by
  refine priced 5002 [(76,p 0x1b35492e520e25062639482c518828c2),(227,p 0x1b35492a4a0e25062239482c518828c2),(76,p 0x1b31492a4a0e25061e314824418820c2),(303,p 0x192d49264a0e25061e314824418820c2)] ?_
  decide +kernel

theorem step43113 : Forces 14 118 12 [1,2,0,0,11,7,9,0,5,0,8,6,4] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step43114 : Forces 14 118 12 [1,2,0,0,0,7,9,11,5,0,8,6,4] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step43115 : Forces 14 118 12 [1,2,0,0,0,7,9,0,5,11,8,6,4] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step22699 : Forces 14 118 11 [1,2,0,0,0,7,9,0,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step43110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43111⟩, step43112⟩, step43113⟩, True.intro⟩, True.intro⟩, step43114⟩, True.intro⟩, step43115⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12328 : Forces 14 118 10 [1,2,0,0,0,7,9,0,5,0,8,6,4] [] Required := by
  refine advance 11 13 ?_ step22699
  decide +kernel

theorem step12329 : Forces 14 118 10 [1,2,0,0,0,7,0,9,5,0,8,6,4] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step12330 : Forces 14 118 10 [1,2,0,0,0,7,0,0,5,9,8,6,4] [] Required := by
  refine collision 8 10 10 12 14 ?_
  decide +kernel

theorem step5460 : Forces 14 118 9 [1,2,0,0,0,7,0,0,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step12324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12325⟩, step12326⟩, step12327⟩, True.intro⟩, step12328⟩, step12329⟩, True.intro⟩, step12330⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2345 : Forces 14 118 8 [1,2,0,0,0,7,0,0,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step5453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5454⟩, step5455⟩, step5456⟩, True.intro⟩, step5457⟩, step5458⟩, True.intro⟩, step5459⟩, step5460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5461 : Forces 14 118 9 [1,2,0,0,0,0,7,0,5,0,0,6,4] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524b94839344f34518828c2),(2,p 0x1b6ca524a9283913cd24418820c2),(2,p 0x6ca528990838f3491c318818c2)] ?_
  decide +kernel

theorem step5462 : Forces 14 118 9 [1,2,8,0,0,0,7,0,5,0,0,6,4] [] Required := by
  refine collision 1 3 11 13 10 ?_
  decide +kernel

theorem step5463 : Forces 14 118 9 [1,2,0,8,0,0,7,0,5,0,0,6,4] [] Required := by
  refine priced 9997 [(204,p 0xdb66a925ca41c9a2394834518828c2),(612,p 0xdb66a925ca41c9a239482c518828c2),(204,p 0xdae52924c941c89e314824418820c2),(204,p 0xdaa52924c941c79a294824418820c2),(409,p 0xb5ac318c)] ?_
  decide +kernel

theorem step5464 : Forces 14 118 9 [1,2,0,0,8,0,7,0,5,0,0,6,4] [] Required := by
  refine priced 9999 [(952,p 0xdb66a9254a41c990628f2c518828c2),(477,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step12331 : Forces 14 118 10 [1,2,0,0,0,8,7,0,5,0,0,6,4] [9] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step12332 : Forces 14 118 10 [1,2,9,0,0,8,7,0,5,0,0,6,4] [] Required := by
  refine priced 2 [(1,p 0xbaa52922108162108),(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step12333 : Forces 14 118 10 [1,2,0,9,0,8,7,0,5,0,0,6,4] [] Required := by
  refine priced 73 [(3,p 0x6db35492e520e250622394834518828c2),(1,p 0x6db31492a4a0e250622394834518828c2),(1,p 0x6db31492a4a0e25061e39482c518828c2),(4,p 0x6d92d492a4a0e25061e314824418820c2),(3,p 0x5ad6)] ?_
  decide +kernel

theorem step12334 : Forces 14 118 10 [1,2,0,0,9,8,7,0,5,0,0,6,4] [] Required := by
  refine priced 9999 [(952,p 0x6db35492a520e250610828f2c518828c2),(477,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step12335 : Forces 14 118 10 [1,2,0,0,0,8,7,9,5,0,0,6,4] [] Required := by
  refine priced 9999 [(769,p 0x36d9aa48b520528e4cf2c518828c2),(385,p 0xdaa529234b24418818c2),(384,p 0xdaa52922c91c318818c2),(385,p 0x2108)] ?_
  decide +kernel

theorem step12336 : Forces 14 118 10 [1,2,0,0,0,8,7,0,5,9,0,6,4] [] Required := by
  refine priced 9999 [(800,p 0x6cd5a86ad25ca41c520c44f34518828c2),(133,p 0x6cd5a86ad254941c420c3cd24418820c2),(134,p 0x6cb5a842103491c318818c2),(266,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step12337 : Forces 14 118 10 [1,2,0,0,0,8,7,0,5,0,9,6,4] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step5465 : Forces 14 118 9 [1,2,0,0,0,8,7,0,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step12331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12332⟩, step12333⟩, step12334⟩, True.intro⟩, True.intro⟩, step12335⟩, True.intro⟩, step12336⟩, step12337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5466 : Forces 14 118 9 [1,2,0,0,0,0,7,8,5,0,0,6,4] [] Required := by
  refine priced 9999 [(476,p 0xdb66a92354816a3954d134618830c2),(119,p 0xdb66a92314814a3934cf2c518828c2),(357,p 0x36b94a48f34b24418820c2),(119,p 0xd94a50f3491c318818c2),(239,p 0xd94a50d2c91c318818c2)] ?_
  decide +kernel

theorem step5467 : Forces 14 118 9 [1,2,0,0,0,0,7,0,5,8,0,6,4] [] Required := by
  refine priced 9998 [(833,p 0xd9ab50d5a4b94839344f34518828c2),(139,p 0xd9ab50d5a4a9483933cb24418820c2),(139,p 0xd5ac990838f3491c318818c2),(139,p 0x18c60e18c4)] ?_
  decide +kernel

theorem step12338 : Forces 14 118 10 [1,2,0,0,0,0,7,0,5,0,8,6,4] [9] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step12339 : Forces 14 118 10 [1,2,9,0,0,0,7,0,5,0,8,6,4] [] Required := by
  refine priced 10 [(1,p 0x366a9254941c99e68a41852082102),(1,p 0x14a5084206962108),(1,p 0x84206962108),(1,p 0x21081a294a)] ?_
  decide +kernel

theorem step12340 : Forces 14 118 10 [1,2,0,9,0,0,7,0,5,0,8,6,4] [] Required := by
  refine priced 10001 [(667,p 0x366a925ca41c9a239482c518828c2),(666,p 0x2e5a924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step12341 : Forces 14 118 10 [1,2,0,0,9,0,7,0,5,0,8,6,4] [] Required := by
  refine priced 10000 [(417,p 0x366a925ca41c990628f2c518828c2),(416,p 0x366a9254941c990628f2c518828c2),(834,p 0x2a52924c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step43116 : Forces 14 118 12 [1,2,0,0,0,9,7,0,5,0,8,6,4] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step43117 : Forces 14 118 12 [1,2,11,0,0,9,7,0,5,0,8,6,4] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step43118 : Forces 14 118 12 [1,2,0,11,0,9,7,0,5,0,8,6,4] [] Required := by
  refine priced 5002 [(76,p 0x1b35492e520e25062639482c518828c2),(227,p 0x1b35492a4a0e25062239482c518828c2),(76,p 0x1b31492a4a0e25061e314824418820c2),(303,p 0x192d49264a0e25061e314824418820c2)] ?_
  decide +kernel

theorem step82383 : Forces 14 118 13 [1,2,0,0,11,9,7,0,5,0,8,6,4] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step82384 : Forces 14 118 13 [1,2,12,0,11,9,7,0,5,0,8,6,4] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step82385 : Forces 14 118 13 [1,2,0,12,11,9,7,0,5,0,8,6,4] [] Required := by
  refine priced 41 [(2,p 0x6cd524b9483894184a0a34518828c2),(2,p 0x6cd524a928389418420a2c518828c2),(1,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step82386 : Forces 14 118 13 [1,2,0,0,11,9,7,12,5,0,8,6,4] [] Required := by
  refine priced 9999 [(278,p 0x366a92314814a38f2c518828c2),(555,p 0x1b2d4914a40d24418820c2),(1389,p 0xa94a48b1c318818c2)] ?_
  decide +kernel

theorem step82387 : Forces 14 118 13 [1,2,0,0,11,9,7,0,5,12,8,6,4] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step43119 : Forces 14 118 12 [1,2,0,0,11,9,7,0,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step82383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82384⟩, step82385⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82386⟩, True.intro⟩, step82387⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43120 : Forces 14 118 12 [1,2,0,0,0,9,7,11,5,0,8,6,4] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step43121 : Forces 14 118 12 [1,2,0,0,0,9,7,0,5,11,8,6,4] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step22700 : Forces 14 118 11 [1,2,0,0,0,9,7,0,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step43116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43117⟩, step43118⟩, step43119⟩, True.intro⟩, True.intro⟩, step43120⟩, True.intro⟩, step43121⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12342 : Forces 14 118 10 [1,2,0,0,0,9,7,0,5,0,8,6,4] [] Required := by
  refine advance 11 13 ?_ step22700
  decide +kernel

theorem step12343 : Forces 14 118 10 [1,2,0,0,0,0,7,9,5,0,8,6,4] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step12344 : Forces 14 118 10 [1,2,0,0,0,0,7,0,5,9,8,6,4] [] Required := by
  refine collision 8 10 10 12 14 ?_
  decide +kernel

theorem step5468 : Forces 14 118 9 [1,2,0,0,0,0,7,0,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step12338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12339⟩, step12340⟩, step12341⟩, step12342⟩, True.intro⟩, step12343⟩, True.intro⟩, step12344⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2346 : Forces 14 118 8 [1,2,0,0,0,0,7,0,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step5461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5462⟩, step5463⟩, step5464⟩, step5465⟩, True.intro⟩, step5466⟩, True.intro⟩, step5467⟩, step5468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2347 : Forces 14 118 8 [1,2,0,0,0,0,0,7,5,0,0,6,4] [] Required := by
  refine priced 10001 [(283,p 0x1b6cd5246a905d54d134618830c2),(202,p 0x1b6cd5246a905534d134618830c2),(121,p 0x1b6cd5246a905534cf34518828c2),(283,p 0x1b5ca52452904d134b24418820c2),(20,p 0x3652944cd2c91c318818c2),(404,p 0x36529444d2c91c318818c2),(41,p 0x16b5863182108)] ?_
  decide +kernel

theorem step2348 : Forces 14 118 8 [1,2,0,0,0,0,0,0,5,7,0,6,4] [] Required := by
  refine priced 10004 [(145,p 0x1b356a1ab49b5554cf34518828c2),(578,p 0x1b356a1ab49755344f34518828c2),(144,p 0x1b356a1ab49755344d34518828c2),(116,p 0x1b356a1ab4954d13cb24418820c2),(29,p 0x2678e63091c318818c2),(433,p 0x3c631818c6)] ?_
  decide +kernel

theorem step5469 : Forces 14 118 9 [1,2,0,0,0,0,0,0,5,0,7,6,4] [8] Required := by
  refine priced 58 [(4,p 0xd9aa49755344f34518828c2),(2,p 0xd94a4954d13cd24418820c2),(2,p 0x14a51344f3491c318818c2)] ?_
  decide +kernel

theorem step5470 : Forces 14 118 9 [1,2,8,0,0,0,0,0,5,0,7,6,4] [] Required := by
  refine collision 1 3 11 13 10 ?_
  decide +kernel

theorem step5471 : Forces 14 118 9 [1,2,0,8,0,0,0,0,5,0,7,6,4] [] Required := by
  refine priced 10000 [(909,p 0x6cd524ba69a239482c518828c2),(76,p 0x5ca5249a689a294824418820c2),(227,p 0x5ca5249a279a294824418820c2),(758,p 0x89e318c)] ?_
  decide +kernel

theorem step5472 : Forces 14 118 9 [1,2,0,0,8,0,0,0,5,0,7,6,4] [] Required := by
  refine priced 10001 [(286,p 0x6cd524baa992628f34618828c2),(285,p 0x6cd524baa990628f2c518828c2),(286,p 0x6cd524aa6990628d2c518828c2),(572,p 0x54a5249a278c628b1c318818c2)] ?_
  decide +kernel

theorem step12345 : Forces 14 118 10 [1,2,0,0,0,8,0,0,5,0,7,6,4] [9] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step12346 : Forces 14 118 10 [1,2,9,0,0,8,0,0,5,0,7,6,4] [] Required := by
  refine priced 10 [(1,p 0x366a9255324e61e68a41852082102),(1,p 0x14a5111ce7162108),(1,p 0x111ce7162108),(1,p 0x44739c294a)] ?_
  decide +kernel

theorem step43122 : Forces 14 118 12 [1,2,0,9,0,8,0,0,5,0,7,6,4] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step43123 : Forces 14 118 12 [1,2,11,9,0,8,0,0,5,0,7,6,4] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step43124 : Forces 14 118 12 [1,2,0,9,11,8,0,0,5,0,7,6,4] [] Required := by
  refine priced 9 [(1,p 0x1b35492a992730839439c82c518828c2)] ?_
  decide +kernel

theorem step82388 : Forces 14 118 13 [1,2,0,9,0,8,11,0,5,0,7,6,4] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step82389 : Forces 14 118 13 [1,2,12,9,0,8,11,0,5,0,7,6,4] [] Required := by
  refine priced 3 [(1,p 0xb94a49321071a2948)] ?_
  decide +kernel

theorem step82390 : Forces 14 118 13 [1,2,0,9,12,8,11,0,5,0,7,6,4] [] Required := by
  refine priced 41 [(2,p 0x6cd524b9483894184a0a34518828c2),(2,p 0x6cd524a928389418420a2c518828c2),(1,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step82391 : Forces 14 118 13 [1,2,0,9,0,8,11,12,5,0,7,6,4] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step82392 : Forces 14 118 13 [1,2,0,9,0,8,11,0,5,12,7,6,4] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step43125 : Forces 14 118 12 [1,2,0,9,0,8,11,0,5,0,7,6,4] [] Required := by
  refine splitGap ?_ step82388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82389⟩, True.intro⟩, step82390⟩, True.intro⟩, True.intro⟩, step82391⟩, True.intro⟩, step82392⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82393 : Forces 14 118 13 [1,2,0,9,0,8,0,11,5,0,7,6,4] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step82394 : Forces 14 118 13 [1,2,12,9,0,8,0,11,5,0,7,6,4] [] Required := by
  refine priced 1 [(1,p 0x14a50739c294a)] ?_
  decide +kernel

theorem step82395 : Forces 14 118 13 [1,2,0,9,12,8,0,11,5,0,7,6,4] [] Required := by
  refine priced 9999 [(952,p 0xd9aa48b520992730839439c82c518828c2),(477,p 0xa52839ce1c318818c2),(952,p 0x39ce)] ?_
  decide +kernel

theorem step159573 : Forces 14 118 15 [1,2,0,9,0,8,12,11,5,0,7,6,4] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159574 : Forces 14 118 15 [1,2,14,9,0,8,12,11,5,0,7,6,4] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step159575 : Forces 14 118 15 [1,2,0,9,14,8,12,11,5,0,7,6,4] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step159576 : Forces 14 118 15 [1,2,0,9,0,8,12,11,5,14,7,6,4] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step130723 : Forces 14 118 14 [1,2,0,9,0,8,12,11,5,0,7,6,4] [] Required := by
  refine splitGap ?_ step159573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159574⟩, True.intro⟩, step159575⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159576⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82396 : Forces 14 118 13 [1,2,0,9,0,8,12,11,5,0,7,6,4] [] Required := by
  refine advance 10 12 ?_ step130723
  decide +kernel

theorem step82397 : Forces 14 118 13 [1,2,0,9,0,8,0,11,5,12,7,6,4] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step43126 : Forces 14 118 12 [1,2,0,9,0,8,0,11,5,0,7,6,4] [] Required := by
  refine splitGap ?_ step82393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82394⟩, True.intro⟩, step82395⟩, True.intro⟩, step82396⟩, True.intro⟩, True.intro⟩, step82397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43127 : Forces 14 118 12 [1,2,0,9,0,8,0,0,5,11,7,6,4] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step22701 : Forces 14 118 11 [1,2,0,9,0,8,0,0,5,0,7,6,4] [] Required := by
  refine splitGap ?_ step43122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43123⟩, True.intro⟩, step43124⟩, True.intro⟩, step43125⟩, step43126⟩, True.intro⟩, step43127⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12347 : Forces 14 118 10 [1,2,0,9,0,8,0,0,5,0,7,6,4] [] Required := by
  refine advance 11 13 ?_ step22701
  decide +kernel

theorem step12348 : Forces 14 118 10 [1,2,0,0,9,8,0,0,5,0,7,6,4] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step12349 : Forces 14 118 10 [1,2,0,0,0,8,9,0,5,0,7,6,4] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step43128 : Forces 14 118 12 [1,2,0,0,0,8,0,9,5,0,7,6,4] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step43129 : Forces 14 118 12 [1,2,11,0,0,8,0,9,5,0,7,6,4] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step82398 : Forces 14 118 13 [1,2,0,11,0,8,0,9,5,0,7,6,4] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step82399 : Forces 14 118 13 [1,2,12,11,0,8,0,9,5,0,7,6,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step82400 : Forces 14 118 13 [1,2,0,11,12,8,0,9,5,0,7,6,4] [] Required := by
  refine priced 10003 [(351,p 0xd9aa48d520a94730939441c834618830c2),(351,p 0xd9aa48d520a92730939439c834618830c2),(526,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step82401 : Forces 14 118 13 [1,2,0,11,0,8,12,9,5,0,7,6,4] [] Required := by
  refine priced 9999 [(952,p 0x366a9229481e314824418820c2),(1429,p 0xa528314a1c318818c2),(2381,p 0x294a)] ?_
  decide +kernel

theorem step82402 : Forces 14 118 13 [1,2,0,11,0,8,0,9,5,12,7,6,4] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step43130 : Forces 14 118 12 [1,2,0,11,0,8,0,9,5,0,7,6,4] [] Required := by
  refine splitGap ?_ step82398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82399⟩, True.intro⟩, step82400⟩, True.intro⟩, step82401⟩, True.intro⟩, True.intro⟩, step82402⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43131 : Forces 14 118 12 [1,2,0,0,11,8,0,9,5,0,7,6,4] [] Required := by
  refine priced 33 [(1,p 0x1b35491aa41528e612729134618830c2),(1,p 0x1b35491aa41524e612728f34618830c2),(3,p 0x54a52488e730b1c318818c2)] ?_
  decide +kernel

theorem step43132 : Forces 14 118 12 [1,2,0,0,0,8,11,9,5,0,7,6,4] [] Required := by
  refine priced 10004 [(455,p 0x1b35491aa40c51c528c4d134618830c2),(151,p 0x6cd5245a903cd24418820c2),(1212,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step43133 : Forces 14 118 12 [1,2,0,0,0,8,0,9,5,11,7,6,4] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step22702 : Forces 14 118 11 [1,2,0,0,0,8,0,9,5,0,7,6,4] [] Required := by
  refine splitGap ?_ step43128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43129⟩, step43130⟩, step43131⟩, True.intro⟩, step43132⟩, True.intro⟩, True.intro⟩, step43133⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12350 : Forces 14 118 10 [1,2,0,0,0,8,0,9,5,0,7,6,4] [] Required := by
  refine advance 11 13 ?_ step22702
  decide +kernel

theorem step12351 : Forces 14 118 10 [1,2,0,0,0,8,0,0,5,9,7,6,4] [] Required := by
  refine priced 58 [(4,p 0xbaa49cc44f34518828c2),(2,p 0xaa641cc3cd24418820c2),(2,p 0x9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step5473 : Forces 14 118 9 [1,2,0,0,0,8,0,0,5,0,7,6,4] [] Required := by
  refine splitGap ?_ step12345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12346⟩, step12347⟩, step12348⟩, True.intro⟩, step12349⟩, step12350⟩, True.intro⟩, step12351⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12352 : Forces 14 118 10 [1,2,0,0,0,0,8,0,5,0,7,6,4] [9] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step12353 : Forces 14 118 10 [1,2,9,0,0,0,8,0,5,0,7,6,4] [] Required := by
  refine priced 10 [(1,p 0x366a9254941c99e68a41852082102),(1,p 0x14a5084206962108),(1,p 0x84206962108),(1,p 0x21081a294a)] ?_
  decide +kernel

theorem step12354 : Forces 14 118 10 [1,2,0,9,0,0,8,0,5,0,7,6,4] [] Required := by
  refine priced 5001 [(265,p 0x366a925ca41c9a239482c518828c2),(38,p 0x366a9254941c99e39482c518828c2),(303,p 0x325a924c941c89e314824418820c2),(76,p 0x2e52924c941c79a294824418820c2),(265,p 0x21081a294a)] ?_
  decide +kernel

theorem step12355 : Forces 14 118 10 [1,2,0,0,9,0,8,0,5,0,7,6,4] [] Required := by
  refine priced 10000 [(417,p 0x366a925ca41c990628f2c518828c2),(416,p 0x366a9254941c990628f2c518828c2),(834,p 0x2a52924c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step12356 : Forces 14 118 10 [1,2,0,0,0,9,8,0,5,0,7,6,4] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step12357 : Forces 14 118 10 [1,2,0,0,0,0,8,9,5,0,7,6,4] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step12358 : Forces 14 118 10 [1,2,0,0,0,0,8,0,5,9,7,6,4] [] Required := by
  refine priced 58 [(4,p 0xb94839344f34518828c2),(2,p 0xa9283913cd24418820c2),(2,p 0x990838f3491c318818c2)] ?_
  decide +kernel

theorem step5474 : Forces 14 118 9 [1,2,0,0,0,0,8,0,5,0,7,6,4] [] Required := by
  refine splitGap ?_ step12352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12353⟩, step12354⟩, step12355⟩, step12356⟩, True.intro⟩, step12357⟩, True.intro⟩, step12358⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5475 : Forces 14 118 9 [1,2,0,0,0,0,0,8,5,0,7,6,4] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step5476 : Forces 14 118 9 [1,2,0,0,0,0,0,0,5,8,7,6,4] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step2349 : Forces 14 118 8 [1,2,0,0,0,0,0,0,5,0,7,6,4] [] Required := by
  refine splitGap ?_ step5469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5470⟩, step5471⟩, step5472⟩, step5473⟩, step5474⟩, step5475⟩, True.intro⟩, step5476⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1262 : Forces 14 118 7 [1,2,0,0,0,0,0,0,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step2341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2342⟩, step2343⟩, step2344⟩, step2345⟩, step2346⟩, step2347⟩, True.intro⟩, step2348⟩, step2349⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
