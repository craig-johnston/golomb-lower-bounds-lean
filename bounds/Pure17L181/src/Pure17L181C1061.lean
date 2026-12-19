import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step89794 : Forces 17 181 15 [1,3,0,0,10,0,0,9,0,8,12,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51931282ea92628f34618830c2),(4,p 0x861418b1ac5192d282ea90628f34618830c2),(12,p 0x861398b1ac5192d282a990628f34518828c2),(8,p 0x85b318b18c51729282688e628b24418820c2),(4,p 0xdb2631629292278c62891c318818c2),(2,p 0xd98c6094a478c63091c318818c2)] ?_
  decide +kernel

theorem step89795 : Forces 17 181 15 [1,3,14,0,10,0,0,9,0,8,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a523c63182108)] ?_
  decide +kernel

theorem step89796 : Forces 17 181 15 [1,3,0,14,10,0,0,9,0,8,12,0,0,6,5,2] [] Required := by
  refine priced 9999 [(296,p 0x430a0c58e628c989417549314418834618830c2),(148,p 0x430a0c58e628c989417548314418834618830c2),(75,p 0x4309ac58c628c96941544831439882c518828c2),(74,p 0x4309ac58c628b96941544831439882c518828c2),(74,p 0x4309ac58c628b96941544831431882c518828c2),(296,p 0x42e98c58c628b96941344731431882c518828c2)] ?_
  decide +kernel

theorem step112482 : Forces 17 181 16 [1,3,0,0,10,14,0,9,0,8,12,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98941728e612728f34618830c2),(4,p 0x430a0c58d628c96941728e610728f34618830c2),(12,p 0x4309cc58d628c96941524e610728f34518828c2),(8,p 0x42d98c58c628b94941320e60e728b24418820c2),(4,p 0x36c98c58a4a488e73091c318818c2),(2,p 0x36631825290e73891c318818c2)] ?_
  decide +kernel

theorem step112483 : Forces 17 181 16 [1,3,15,0,10,14,0,9,0,8,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c12948739c2108)] ?_
  decide +kernel

theorem step142295 : Forces 17 181 17 [1,3,0,15,10,14,0,9,0,8,12,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a0b94730939439c834618830c2),(4,p 0x2185062c6b1464b4a0b94730839439c834618830c2),(12,p 0x2184e62c6b1464b4a0a92730839439c834518828c2),(8,p 0x10b66316318a2e52504c839839ca24418820c2),(4,p 0xdb2631629292239cc1c318818c2),(2,p 0xd98c6094a439ce1c318818c2)] ?_
  decide +kernel

theorem step142296 : Forces 17 181 17 [1,3,16,15,10,14,0,9,0,8,12,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step142297 : Forces 17 181 17 [1,3,0,15,10,14,16,9,0,8,12,0,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step142298 : Forces 17 181 17 [1,3,0,15,10,14,0,9,16,8,12,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step142299 : Forces 17 181 17 [1,3,0,15,10,14,0,9,0,8,12,16,0,6,5,2] [] Required := by
  refine priced 9999 [(513,p 0x10a0d6106ac735464c4a0b94730939441c834618830c2),(256,p 0x10a0d60e6ac6b5464b4a0a92730839439c834618830c2),(257,p 0x94a439ce1c318818c2)] ?_
  decide +kernel

theorem step142300 : Forces 17 181 17 [1,3,0,15,10,14,0,9,0,8,12,0,16,6,5,2] [] Required := by
  refine priced 9996 [(333,p 0x85062c83146cc4a0b94730939441c834618830c2),(1000,p 0xc98c59525282239cc1c318818c2),(1000,p 0xc98c58a4a441ce1c318818c2)] ?_
  decide +kernel

theorem step112484 : Forces 17 181 16 [1,3,0,15,10,14,0,9,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step142295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142296⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142297⟩, True.intro⟩, step142298⟩, True.intro⟩, True.intro⟩, step142299⟩, step142300⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112485 : Forces 17 181 16 [1,3,0,0,10,14,15,9,0,8,12,0,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 24 ?_
  decide +kernel

theorem step112486 : Forces 17 181 16 [1,3,0,0,10,14,0,9,15,8,12,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step112487 : Forces 17 181 16 [1,3,0,0,10,14,0,9,0,8,12,15,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x2141ac20d58f6a8c98941728e612729134618830c2),(1,p 0x6b5a25290e73891c318818c2),(1,p 0x4a521ce71218c6)] ?_
  decide +kernel

theorem step112488 : Forces 17 181 16 [1,3,0,0,10,14,0,9,0,8,12,0,15,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x10a0c590628c98941728e612729134618830c2),(769,p 0x63185494a088e730b1c318818c2),(513,p 0x631825290e73891c318818c2)] ?_
  decide +kernel

theorem step89797 : Forces 17 181 15 [1,3,0,0,10,14,0,9,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step112482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112483⟩, step112484⟩, True.intro⟩, True.intro⟩, step112485⟩, True.intro⟩, step112486⟩, True.intro⟩, True.intro⟩, step112487⟩, step112488⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112489 : Forces 17 181 16 [1,3,0,0,10,0,14,9,0,8,12,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step112490 : Forces 17 181 16 [1,3,15,0,10,0,14,9,0,8,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1294863182108)] ?_
  decide +kernel

theorem step142301 : Forces 17 181 17 [1,3,0,15,10,0,14,9,0,8,12,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step142302 : Forces 17 181 17 [1,3,16,15,10,0,14,9,0,8,12,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step165449 : Forces 17 181 18 [1,3,0,15,10,16,14,9,0,8,12,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step165450 : Forces 17 181 18 [1,3,17,15,10,16,14,9,0,8,12,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step165451 : Forces 17 181 18 [1,3,0,15,10,16,14,9,17,8,12,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 25 ?_
  decide +kernel

theorem step175005 : Forces 17 181 19 [1,3,0,15,10,16,14,9,0,8,12,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step175006 : Forces 17 181 19 [1,3,18,15,10,16,14,9,0,8,12,17,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 37 ?_
  decide +kernel

theorem step175007 : Forces 17 181 19 [1,3,0,15,10,16,14,9,18,8,12,17,0,6,5,2] [] Required := by
  refine collision 3 7 8 12 55 ?_
  decide +kernel

theorem step175008 : Forces 17 181 19 [1,3,0,15,10,16,14,9,0,8,12,17,18,6,5,2] [] Required := by
  refine collision 10 12 12 15 29 ?_
  decide +kernel

theorem step165452 : Forces 17 181 18 [1,3,0,15,10,16,14,9,0,8,12,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step175005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175006⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175007⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175008⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165453 : Forces 17 181 18 [1,3,0,15,10,16,14,9,0,8,12,0,17,6,5,2] [] Required := by
  refine collision 5 7 12 16 30 ?_
  decide +kernel

theorem step142303 : Forces 17 181 17 [1,3,0,15,10,16,14,9,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step165449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165450⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165451⟩, True.intro⟩, True.intro⟩, step165452⟩, step165453⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142304 : Forces 17 181 17 [1,3,0,15,10,0,14,9,16,8,12,0,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step165454 : Forces 17 181 18 [1,3,0,15,10,0,14,9,0,8,12,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e549314398834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e548314398834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e4c8314398834518828c2),(8,p 0x2135ac2e5250252722398a24418820c2),(4,p 0x6b5a29291e318a1c318818c2),(2,p 0x1ad6894a4318c1c318818c2)] ?_
  decide +kernel

theorem step165455 : Forces 17 181 18 [1,3,17,15,10,0,14,9,0,8,12,16,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 36 ?_
  decide +kernel

theorem step175009 : Forces 17 181 19 [1,3,0,15,10,17,14,9,0,8,12,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step175010 : Forces 17 181 19 [1,3,18,15,10,17,14,9,0,8,12,16,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 36 ?_
  decide +kernel

theorem step175011 : Forces 17 181 19 [1,3,0,15,10,17,14,9,18,8,12,16,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 27 ?_
  decide +kernel

theorem step175012 : Forces 17 181 19 [1,3,0,15,10,17,14,9,0,8,12,16,18,6,5,2] [] Required := by
  refine collision 5 7 12 16 31 ?_
  decide +kernel

theorem step165456 : Forces 17 181 18 [1,3,0,15,10,17,14,9,0,8,12,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step175009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175010⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175011⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175012⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165457 : Forces 17 181 18 [1,3,0,15,10,0,14,9,17,8,12,16,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 25 ?_
  decide +kernel

theorem step165458 : Forces 17 181 18 [1,3,0,15,10,0,14,9,0,8,12,16,17,6,5,2] [] Required := by
  refine collision 10 12 12 15 28 ?_
  decide +kernel

theorem step142305 : Forces 17 181 17 [1,3,0,15,10,0,14,9,0,8,12,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step165454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165455⟩, True.intro⟩, True.intro⟩, step165456⟩, True.intro⟩, True.intro⟩, step165457⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165458⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142306 : Forces 17 181 17 [1,3,0,15,10,0,14,9,0,8,12,0,16,6,5,2] [] Required := by
  refine priced 10004 [(417,p 0x85062c731464b4a05a4e4c831439882c518828c2),(1250,p 0xc98c59525281e318a1c318818c2),(833,p 0x32631629291e318a1c318818c2)] ?_
  decide +kernel

theorem step112491 : Forces 17 181 16 [1,3,0,15,10,0,14,9,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step142301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142302⟩, True.intro⟩, True.intro⟩, step142303⟩, True.intro⟩, True.intro⟩, step142304⟩, True.intro⟩, True.intro⟩, step142305⟩, step142306⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142307 : Forces 17 181 17 [1,3,0,0,10,15,14,9,0,8,12,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292612928f34618830c2),(4,p 0x10c28316358a325a502d2714930f34618830c2),(12,p 0x10c27316358a325a50292712930f34518828c2),(8,p 0x85b318b18c517292812938b24418820c2),(4,p 0x6d9318b1494891c318818c2),(2,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step142308 : Forces 17 181 17 [1,3,16,0,10,15,14,9,0,8,12,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step165459 : Forces 17 181 18 [1,3,0,16,10,15,14,9,0,8,12,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step165460 : Forces 17 181 18 [1,3,17,16,10,15,14,9,0,8,12,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step165461 : Forces 17 181 18 [1,3,0,16,10,15,14,9,17,8,12,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step165462 : Forces 17 181 18 [1,3,0,16,10,15,14,9,0,8,12,17,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 29 ?_
  decide +kernel

theorem step165463 : Forces 17 181 18 [1,3,0,16,10,15,14,9,0,8,12,0,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step142309 : Forces 17 181 17 [1,3,0,16,10,15,14,9,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step165459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165460⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165461⟩, True.intro⟩, True.intro⟩, step165462⟩, step165463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142310 : Forces 17 181 17 [1,3,0,0,10,15,14,9,16,8,12,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step165464 : Forces 17 181 18 [1,3,0,0,10,15,14,9,0,8,12,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292612928f34618830c2),(4,p 0x8506b0835635aa325a502d2714930f34618830c2),(12,p 0x8506b0735635aa325a50292712930f34518828c2),(8,p 0x109ad617292812938b24418820c2),(4,p 0x35ad1494891c318818c2),(2,p 0x35ad1294891c318818c2)] ?_
  decide +kernel

theorem step165465 : Forces 17 181 18 [1,3,17,0,10,15,14,9,0,8,12,16,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step165466 : Forces 17 181 18 [1,3,0,17,10,15,14,9,0,8,12,16,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x42835841ab1cd519312816938a4984a4a34618830c2),(666,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step165467 : Forces 17 181 18 [1,3,0,0,10,15,14,9,17,8,12,16,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step165468 : Forces 17 181 18 [1,3,0,0,10,15,14,9,0,8,12,16,17,6,5,2] [] Required := by
  refine collision 10 12 12 15 28 ?_
  decide +kernel

theorem step142311 : Forces 17 181 17 [1,3,0,0,10,15,14,9,0,8,12,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step165464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165465⟩, step165466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165467⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165468⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142312 : Forces 17 181 17 [1,3,0,0,10,15,14,9,0,8,12,0,16,6,5,2] [] Required := by
  refine collision 5 7 12 16 29 ?_
  decide +kernel

theorem step112492 : Forces 17 181 16 [1,3,0,0,10,15,14,9,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step142307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142308⟩, step142309⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142310⟩, True.intro⟩, True.intro⟩, step142311⟩, step142312⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112493 : Forces 17 181 16 [1,3,0,0,10,0,14,9,15,8,12,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step142313 : Forces 17 181 17 [1,3,0,0,10,0,14,9,0,8,12,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49ca92628f34618830c2),(4,p 0x2141ac20d58d6a8c96940b49ca90628f34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c990628f34518828c2),(8,p 0x84d6b0b94940949c88e628b24418820c2),(4,p 0x1ad68a4a478c62891c318818c2),(2,p 0x6b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step142314 : Forces 17 181 17 [1,3,16,0,10,0,14,9,0,8,12,15,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step165469 : Forces 17 181 18 [1,3,0,16,10,0,14,9,0,8,12,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e549314398834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e548314398834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e4c8314398834518828c2),(8,p 0x2135ac2e5250252722398a24418820c2),(4,p 0x6b5a29291e318a1c318818c2),(2,p 0x1ad6894a4318c1c318818c2)] ?_
  decide +kernel

theorem step165470 : Forces 17 181 18 [1,3,17,16,10,0,14,9,0,8,12,15,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step165471 : Forces 17 181 18 [1,3,0,16,10,17,14,9,0,8,12,15,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step165472 : Forces 17 181 18 [1,3,0,16,10,0,14,9,17,8,12,15,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 26 ?_
  decide +kernel

theorem step165473 : Forces 17 181 18 [1,3,0,16,10,0,14,9,0,8,12,15,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step142315 : Forces 17 181 17 [1,3,0,16,10,0,14,9,0,8,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step165469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165470⟩, True.intro⟩, True.intro⟩, step165471⟩, True.intro⟩, True.intro⟩, step165472⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142316 : Forces 17 181 17 [1,3,0,0,10,16,14,9,0,8,12,15,0,6,5,2] [] Required := by
  refine priced 10004 [(333,p 0x10a0d6106ac835464c4a05a4e292612929134618830c2),(334,p 0x10a0d6106ac735464c4a05a4e292612929134618830c2),(666,p 0x1294891c318818c2)] ?_
  decide +kernel

theorem step142317 : Forces 17 181 17 [1,3,0,0,10,0,14,9,16,8,12,15,0,6,5,2] [] Required := by
  refine priced 10002 [(444,p 0x2141ac20d5906a8a92629134618830c2),(223,p 0x10a0d60d6ac890628d2c518828c2),(889,p 0xd6b468c628b1c318818c2)] ?_
  decide +kernel

theorem step142318 : Forces 17 181 17 [1,3,0,0,10,0,14,9,0,8,12,15,16,6,5,2] [] Required := by
  refine collision 10 12 12 15 27 ?_
  decide +kernel

theorem step112494 : Forces 17 181 16 [1,3,0,0,10,0,14,9,0,8,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step142313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142314⟩, step142315⟩, True.intro⟩, step142316⟩, True.intro⟩, True.intro⟩, step142317⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112495 : Forces 17 181 16 [1,3,0,0,10,0,14,9,0,8,12,0,15,6,5,2] [] Required := by
  refine priced 3 [(1,p 0x3663165494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step89798 : Forces 17 181 15 [1,3,0,0,10,0,14,9,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step112489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112490⟩, step112491⟩, True.intro⟩, step112492⟩, True.intro⟩, True.intro⟩, step112493⟩, True.intro⟩, True.intro⟩, step112494⟩, step112495⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89799 : Forces 17 181 15 [1,3,0,0,10,0,0,9,14,8,12,0,0,6,5,2] [] Required := by
  refine priced 10000 [(78,p 0x430a0c5906286b1231882ea92629134618830c2),(387,p 0x430a0c58e628631231882ea92629134618830c2),(233,p 0x859318b2278c628b24318818c2),(1162,p 0x759318b2268c628b1c318818c2),(466,p 0x739c2108)] ?_
  decide +kernel

theorem step89800 : Forces 17 181 15 [1,3,0,0,10,0,0,9,0,8,12,14,0,6,5,2] [] Required := by
  refine priced 10000 [(256,p 0x42835841ab20d51931282ea92629134618830c2),(257,p 0x42835841ab1cd51931282ea92629134618830c2),(256,p 0x2141ac1ad5992d282a890628d2c518828c2),(513,p 0x94a478c63091c318818c2)] ?_
  decide +kernel

theorem step89801 : Forces 17 181 15 [1,3,0,0,10,0,0,9,0,8,12,0,14,6,5,2] [] Required := by
  refine collision 9 11 12 14 20 ?_
  decide +kernel

theorem step71603 : Forces 17 181 14 [1,3,0,0,10,0,0,9,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89795⟩, step89796⟩, True.intro⟩, step89797⟩, step89798⟩, True.intro⟩, step89799⟩, True.intro⟩, True.intro⟩, step89800⟩, step89801⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53357 : Forces 17 181 13 [1,3,0,0,10,0,0,9,0,8,12,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71603
  decide +kernel

theorem step89802 : Forces 17 181 15 [1,3,0,0,10,0,0,9,0,8,0,12,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282ea92628f34618830c2),(4,p 0x8506b109ab5192d282ea90628f34618830c2),(12,p 0x8506b0e9ab5192d282a990628f34518828c2),(8,p 0x84d6b0c98b51729282688e628b24418820c2),(4,p 0x35ad325ad429292278c62891c318818c2),(2,p 0x35ad16b5894a478c63091c318818c2)] ?_
  decide +kernel

theorem step89803 : Forces 17 181 15 [1,3,14,0,10,0,0,9,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac4a523c63182108)] ?_
  decide +kernel

theorem step89804 : Forces 17 181 15 [1,3,0,14,10,0,0,9,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a8c96941544831439882c518828c2)] ?_
  decide +kernel

theorem step112496 : Forces 17 181 16 [1,3,0,0,10,14,0,9,0,8,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step112497 : Forces 17 181 16 [1,3,15,0,10,14,0,9,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step112498 : Forces 17 181 16 [1,3,0,15,10,14,0,9,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3662d464b4a0a90730839439c82c518828c2)] ?_
  decide +kernel

theorem step112499 : Forces 17 181 16 [1,3,0,0,10,14,15,9,0,8,0,12,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 24 ?_
  decide +kernel

theorem step112500 : Forces 17 181 16 [1,3,0,0,10,14,0,9,15,8,0,12,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step112501 : Forces 17 181 16 [1,3,0,0,10,14,0,9,0,8,15,12,0,6,5,2] [] Required := by
  refine priced 10004 [(333,p 0x2141ac20d5906a8c98941728e612729134618830c2),(334,p 0x2141ac20d58e6a8c98941728e612729134618830c2),(666,p 0x25290e73891c318818c2)] ?_
  decide +kernel

theorem step112502 : Forces 17 181 16 [1,3,0,0,10,14,0,9,0,8,0,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e612728f34618830c2),(4,p 0x84d5a8c96941728e610728f34618830c2),(12,p 0x74d5a8c96941524e610728f34518828c2),(8,p 0x64c5a8b94941320e60e728b24418820c2),(4,p 0xc96b50a4a488e73091c318818c2),(2,p 0x5ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step89805 : Forces 17 181 15 [1,3,0,0,10,14,0,9,0,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step112496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112497⟩, step112498⟩, True.intro⟩, True.intro⟩, step112499⟩, True.intro⟩, step112500⟩, True.intro⟩, step112501⟩, True.intro⟩, step112502⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112503 : Forces 17 181 16 [1,3,0,0,10,0,14,9,0,8,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49ca92628f34618830c2),(4,p 0x42835884d5a8c96940b49ca90628f34618830c2),(12,p 0x42835874d5a8c96940a49c990628f34518828c2),(8,p 0x426b5864c5a8b94940949c88e628b24418820c2),(4,p 0xd6b4c96b50a4a478c62891c318818c2),(2,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step112504 : Forces 17 181 16 [1,3,15,0,10,0,14,9,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step112505 : Forces 17 181 16 [1,3,0,15,10,0,14,9,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 10000 [(556,p 0x2141ac3662d464b4a0524e4c831439882c518828c2),(555,p 0x2141ac3662d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step142319 : Forces 17 181 17 [1,3,0,0,10,15,14,9,0,8,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step142320 : Forces 17 181 17 [1,3,16,0,10,15,14,9,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 10000 [(556,p 0x8506b0d98b5192d2814938949868a41852082902),(555,p 0x4283586cc5a8b96940a49c68a41852082902)] ?_
  decide +kernel

theorem step142321 : Forces 17 181 17 [1,3,0,16,10,15,14,9,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 10000 [(270,p 0x42835874d5a8c96940a49c4a4c34518828c2),(541,p 0x4283586cc5a8c96940a49c4a4c2c518828c2),(270,p 0x2141ac3262d45ca4a0524e2c518828c2)] ?_
  decide +kernel

theorem step142322 : Forces 17 181 17 [1,3,0,0,10,15,14,9,16,8,0,12,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step165474 : Forces 17 181 18 [1,3,0,0,10,15,14,9,0,8,16,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292612928f34618830c2),(4,p 0x8506b0835635aa325a502d2714930f34618830c2),(12,p 0x8506b0735635aa325a50292712930f34518828c2),(8,p 0x109ad617292812938b24418820c2),(4,p 0x35ad1494891c318818c2),(2,p 0x35ad1294891c318818c2)] ?_
  decide +kernel

theorem step175013 : Forces 17 181 19 [1,3,17,0,10,15,14,9,0,8,16,12,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa3262502d2714930949478c41862083102),(4,p 0x42835841ab1ad5192d2816938a49878c41862083102),(12,p 0x42835839ab1ad5192d2814938949878c41852082902),(8,p 0x84d6b0b94940949c58841842082102),(4,p 0x1ad68a4a42108),(2,p 0x1ad6894a42108)] ?_
  decide +kernel

theorem step175014 : Forces 17 181 19 [1,3,17,18,10,15,14,9,0,8,16,12,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 28 ?_
  decide +kernel

theorem step177395 : Forces 17 181 20 [1,3,17,0,10,15,14,9,18,8,16,12,0,6,5,2] [19] Required := by
  refine priced 282 [(8,p 0x2141ac20d58d6a878c41862083102),(12,p 0x2141ac1cd58d6a878c41852082902),(8,p 0x84d6b058841842082102),(6,p 0xd6b42108)] ?_
  decide +kernel

theorem step177396 : Forces 17 181 20 [1,3,17,19,10,15,14,9,18,8,16,12,0,6,5,2] [] Required := by
  refine collision 2 4 9 12 36 ?_
  decide +kernel

theorem step177397 : Forces 17 181 20 [1,3,17,0,10,15,14,9,18,8,16,12,19,6,5,2] [] Required := by
  refine collision 4 6 12 14 25 ?_
  decide +kernel

theorem step175015 : Forces 17 181 19 [1,3,17,0,10,15,14,9,18,8,16,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step177395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177396⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175016 : Forces 17 181 19 [1,3,17,0,10,15,14,9,0,8,16,12,18,6,5,2] [] Required := by
  refine collision 5 7 12 15 29 ?_
  decide +kernel

theorem step165475 : Forces 17 181 18 [1,3,17,0,10,15,14,9,0,8,16,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step175013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175015⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175016⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165476 : Forces 17 181 18 [1,3,0,17,10,15,14,9,0,8,16,12,0,6,5,2] [] Required := by
  refine priced 14 [(1,p 0x42835841ab1cd519312816938a4984a4a34618830c2)] ?_
  decide +kernel

theorem step165477 : Forces 17 181 18 [1,3,0,0,10,15,14,9,17,8,16,12,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step165478 : Forces 17 181 18 [1,3,0,0,10,15,14,9,0,8,16,12,17,6,5,2] [] Required := by
  refine collision 10 12 12 15 28 ?_
  decide +kernel

theorem step142323 : Forces 17 181 17 [1,3,0,0,10,15,14,9,0,8,16,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step165474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165475⟩, step165476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165477⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165478⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142324 : Forces 17 181 17 [1,3,0,0,10,15,14,9,0,8,0,12,16,6,5,2] [] Required := by
  refine collision 5 7 12 16 29 ?_
  decide +kernel

theorem step112506 : Forces 17 181 16 [1,3,0,0,10,15,14,9,0,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step142319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142320⟩, step142321⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142322⟩, True.intro⟩, step142323⟩, True.intro⟩, step142324⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112507 : Forces 17 181 16 [1,3,0,0,10,0,14,9,15,8,0,12,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step112508 : Forces 17 181 16 [1,3,0,0,10,0,14,9,0,8,15,12,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step112509 : Forces 17 181 16 [1,3,0,0,10,0,14,9,0,8,0,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49ca92628f34618830c2),(4,p 0x84d5a8c96940b49ca90628f34618830c2),(12,p 0x74d5a8c96940a49c990628f34518828c2),(8,p 0x64c5a8b94940949c88e628b24418820c2),(4,p 0xc96b50a4a478c62891c318818c2),(2,p 0x5ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step89806 : Forces 17 181 15 [1,3,0,0,10,0,14,9,0,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step112503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112504⟩, step112505⟩, True.intro⟩, step112506⟩, True.intro⟩, True.intro⟩, step112507⟩, True.intro⟩, step112508⟩, True.intro⟩, step112509⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89807 : Forces 17 181 15 [1,3,0,0,10,0,0,9,14,8,0,12,0,6,5,2] [] Required := by
  refine priced 10002 [(308,p 0x42835884e5a862d231682ea92628f34618830c2),(615,p 0x4283586cc5a862d22d682a990628d2c518828c2),(154,p 0x6b5a2d6b1e68c62891c318818c2),(308,p 0x16b58f18c61218c6)] ?_
  decide +kernel

theorem step89808 : Forces 17 181 15 [1,3,0,0,10,0,0,9,0,8,14,12,0,6,5,2] [] Required := by
  refine priced 10000 [(256,p 0x42835841ab20d51931282ea92629134618830c2),(257,p 0x42835841ab1cd51931282ea92629134618830c2),(256,p 0x2141ac1ad5992d282a890628d2c518828c2),(513,p 0x94a478c63091c318818c2)] ?_
  decide +kernel

theorem step89809 : Forces 17 181 15 [1,3,0,0,10,0,0,9,0,8,0,12,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282ea92628f34618830c2),(4,p 0x109ab5192d282ea90628f34618830c2),(12,p 0xe9ab5192d282a990628f34518828c2),(8,p 0xc98b51729282688e628b24418820c2),(4,p 0x325ad429292278c62891c318818c2),(2,p 0x16b5894a478c63091c318818c2)] ?_
  decide +kernel

theorem step71604 : Forces 17 181 14 [1,3,0,0,10,0,0,9,0,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step89802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89803⟩, step89804⟩, True.intro⟩, step89805⟩, step89806⟩, True.intro⟩, step89807⟩, True.intro⟩, step89808⟩, True.intro⟩, step89809⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53358 : Forces 17 181 13 [1,3,0,0,10,0,0,9,0,8,0,12,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71604
  decide +kernel

theorem step53359 : Forces 17 181 13 [1,3,0,0,10,0,0,9,0,8,0,0,12,6,5,2] [] Required := by
  refine priced 9999 [(196,p 0x4309cb5192d282ea92628f34618830c2),(588,p 0x42e9ab5192d282a990628f34518828c2),(196,p 0x32c96b51525282278c628b1c318818c2),(196,p 0x32b96b51525281e68c628b1c318818c2),(197,p 0xcae5ad429291e68c62891c318818c2)] ?_
  decide +kernel

theorem step53360 : Forces 17 181 13 [1,3,0,0,0,10,0,9,0,8,0,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c309ab51931282e51cc4cf34618830c2),(4,p 0x10c309ab5192d282e51cc44f34618830c2),(12,p 0x10c2e9ab5192d282a49cc44f34518828c2),(8,p 0x10b6c98b51729282641cc3cb24418820c2),(4,p 0x36cb25ad429292239cc3491c318818c2),(2,p 0x36c96b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step53361 : Forces 17 181 13 [1,3,12,0,0,10,0,9,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b64b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step53362 : Forces 17 181 13 [1,3,0,12,0,10,0,9,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 9996 [(333,p 0x86184e5a8c98941728e626414834618830c2),(334,p 0x85d64c5a8b94941320e61e314824418820c2),(666,p 0x85b64c5a8b94941120e61e314824418820c2),(667,p 0x6318)] ?_
  decide +kernel

theorem step89810 : Forces 17 181 15 [1,3,0,0,12,10,0,9,0,8,0,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x86184d5a8c98941728e612728f34618830c2),(4,p 0x86184d5a8c96941728e610728f34618830c2),(12,p 0x86174d5a8c96941524e610728f34518828c2),(8,p 0x85b64c5a8b94941320e60e728b24418820c2),(4,p 0xdb2c96b50a4a488e73091c318818c2),(2,p 0xdb25ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step89811 : Forces 17 181 15 [1,3,14,0,12,10,0,9,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6d92d6b12948739c2108)] ?_
  decide +kernel

theorem step89812 : Forces 17 181 15 [1,3,0,14,12,10,0,9,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 10004 [(385,p 0x430c272d464c4a0b94730939441c834618830c2),(256,p 0x430ba62d464b4a0a92730839439c834618830c2),(128,p 0x21759316a2e52504c839839ca24418820c2),(257,p 0x216d9316a2e525044839839ca24418820c2)] ?_
  decide +kernel

theorem step112510 : Forces 17 181 16 [1,3,0,0,12,10,14,9,0,8,0,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430c26ad464c4a05a4e292612928f34618830c2),(4,p 0x21861356a325a502d2714930f34618830c2),(12,p 0x2185d356a325a50292712930f34518828c2),(8,p 0x10b6c98b517292812938b24418820c2),(4,p 0x1b6592d6a1494891c318818c2),(2,p 0x6d92d6b1294891c318818c2)] ?_
  decide +kernel

theorem step112511 : Forces 17 181 16 [1,3,15,0,12,10,14,9,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36c96b5894a42108)] ?_
  decide +kernel

theorem step112512 : Forces 17 181 16 [1,3,0,15,12,10,14,9,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 21 [(1,p 0x10c309ab519312816938a4984a4a34618830c2),(1,p 0x430b262d45ca4a0524e2c518828c2)] ?_
  decide +kernel

theorem step112513 : Forces 17 181 16 [1,3,0,0,12,10,14,9,15,8,0,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step112514 : Forces 17 181 16 [1,3,0,0,12,10,14,9,0,8,15,0,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step142325 : Forces 17 181 17 [1,3,0,0,12,10,14,9,0,8,0,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step142326 : Forces 17 181 17 [1,3,16,0,12,10,14,9,0,8,0,15,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x42835864c5a8b94940a49c68a41852082902),(1,p 0xe6b4b96b50a4a42108),(1,p 0xd6b4b96b50a4a42108)] ?_
  decide +kernel

theorem step142327 : Forces 17 181 17 [1,3,0,16,12,10,14,9,0,8,0,15,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a8b96940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step142328 : Forces 17 181 17 [1,3,0,0,12,10,14,9,16,8,0,15,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step142329 : Forces 17 181 17 [1,3,0,0,12,10,14,9,0,8,16,15,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step142330 : Forces 17 181 17 [1,3,0,0,12,10,14,9,0,8,0,15,16,6,5,2] [] Required := by
  refine collision 4 6 12 14 22 ?_
  decide +kernel

theorem step112515 : Forces 17 181 16 [1,3,0,0,12,10,14,9,0,8,0,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step142325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142326⟩, step142327⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142328⟩, True.intro⟩, step142329⟩, True.intro⟩, step142330⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112516 : Forces 17 181 16 [1,3,0,0,12,10,14,9,0,8,0,0,15,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x3ec98b517292812938d24418820c2)] ?_
  decide +kernel

theorem step89813 : Forces 17 181 15 [1,3,0,0,12,10,14,9,0,8,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step112510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112511⟩, step112512⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112513⟩, True.intro⟩, step112514⟩, step112515⟩, step112516⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89814 : Forces 17 181 15 [1,3,0,0,12,10,0,9,14,8,0,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step89815 : Forces 17 181 15 [1,3,0,0,12,10,0,9,0,8,14,0,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step112517 : Forces 17 181 16 [1,3,0,0,12,10,0,9,0,8,0,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step112518 : Forces 17 181 16 [1,3,15,0,12,10,0,9,0,8,0,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step112519 : Forces 17 181 16 [1,3,0,15,12,10,0,9,0,8,0,14,0,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x2141ac4272d464c4a0a94730939441c834618830c2),(1,p 0x2141ac3a6ad464b4a0a94730839439c834618830c2),(1,p 0x2d6b12948739c18c6)] ?_
  decide +kernel

theorem step142331 : Forces 17 181 17 [1,3,0,0,12,10,15,9,0,8,0,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step165479 : Forces 17 181 18 [1,3,16,0,12,10,15,9,0,8,0,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step165480 : Forces 17 181 18 [1,3,16,17,12,10,15,9,0,8,0,14,0,6,5,2] [] Required := by
  refine collision 0 4 4 7 37 ?_
  decide +kernel

theorem step165481 : Forces 17 181 18 [1,3,16,0,12,10,15,9,17,8,0,14,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step165482 : Forces 17 181 18 [1,3,16,0,12,10,15,9,0,8,17,14,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step165483 : Forces 17 181 18 [1,3,16,0,12,10,15,9,0,8,0,14,17,6,5,2] [] Required := by
  refine collision 4 7 11 14 37 ?_
  decide +kernel

theorem step142332 : Forces 17 181 17 [1,3,16,0,12,10,15,9,0,8,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step165479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165480⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165481⟩, True.intro⟩, step165482⟩, True.intro⟩, step165483⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142333 : Forces 17 181 17 [1,3,0,16,12,10,15,9,0,8,0,14,0,6,5,2] [] Required := by
  refine priced 10001 [(132,p 0x8506b109cb519312816938a4984a4a34618830c2),(131,p 0x8506b109ab519312816938a4984a4a34618830c2),(132,p 0x8506b109ab5192d2814938a4984a4a34618830c2),(526,p 0x4283586cc5a8b96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step142334 : Forces 17 181 17 [1,3,0,0,12,10,15,9,16,8,0,14,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step142335 : Forces 17 181 17 [1,3,0,0,12,10,15,9,0,8,16,14,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step142336 : Forces 17 181 17 [1,3,0,0,12,10,15,9,0,8,0,14,16,6,5,2] [] Required := by
  refine collision 4 6 12 14 22 ?_
  decide +kernel

theorem step112520 : Forces 17 181 16 [1,3,0,0,12,10,15,9,0,8,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step142331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142332⟩, step142333⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142334⟩, True.intro⟩, step142335⟩, True.intro⟩, step142336⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142337 : Forces 17 181 17 [1,3,0,0,12,10,0,9,15,8,0,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e612728f34618830c2),(4,p 0x2141ac426ad4316916b41728e610728f34618830c2),(12,p 0x2141ac3a6ad4316916b41524e610728f34518828c2),(8,p 0x109ad619316a16b49320e60e728b24418820c2),(4,p 0x6b5a64b5a888e73091c318818c2),(2,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step142338 : Forces 17 181 17 [1,3,16,0,12,10,0,9,15,8,0,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b58739c2108)] ?_
  decide +kernel

theorem step142339 : Forces 17 181 17 [1,3,0,16,12,10,0,9,15,8,0,14,0,6,5,2] [] Required := by
  refine priced 34 [(1,p 0x10a0d621396a18b48c5a0b94730939441c834618830c2),(1,p 0x10a0d61d356a18b48c5a0a94730839439c834618830c2),(1,p 0x8506b0d98b50c5a45ad054939841ca34518828c2)] ?_
  decide +kernel

theorem step142340 : Forces 17 181 17 [1,3,0,0,12,10,16,9,15,8,0,14,0,6,5,2] [] Required := by
  refine priced 9999 [(392,p 0x42835884e5a862d2316816b39134618830c2),(392,p 0x2141ac3662d4316916b40f2c518828c2),(392,p 0xe6b4b96b5091c318818c2),(197,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step142341 : Forces 17 181 17 [1,3,0,0,12,10,0,9,15,8,16,14,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step142342 : Forces 17 181 17 [1,3,0,0,12,10,0,9,15,8,0,14,16,6,5,2] [] Required := by
  refine collision 4 6 12 14 22 ?_
  decide +kernel

theorem step112521 : Forces 17 181 16 [1,3,0,0,12,10,0,9,15,8,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step142337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142338⟩, step142339⟩, True.intro⟩, True.intro⟩, step142340⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142341⟩, True.intro⟩, step142342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142343 : Forces 17 181 17 [1,3,0,0,12,10,0,9,0,8,15,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98941728e612728f34618830c2),(4,p 0x2141ac20d58d6a8c96941728e610728f34618830c2),(12,p 0x2141ac1cd58d6a8c96941524e610728f34518828c2),(8,p 0x84d6b0b94941320e60e728b24418820c2),(4,p 0x1ad68a4a488e73091c318818c2),(2,p 0x6b5a25290e73891c318818c2)] ?_
  decide +kernel

theorem step142344 : Forces 17 181 17 [1,3,16,0,12,10,0,9,0,8,15,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad12948739c2108)] ?_
  decide +kernel

theorem step142345 : Forces 17 181 17 [1,3,0,16,12,10,0,9,0,8,15,14,0,6,5,2] [] Required := by
  refine priced 9999 [(513,p 0x10a0d6106ac735464c4a0b94730939441c834618830c2),(256,p 0x10a0d60e6ac6b5464b4a0a92730839439c834618830c2),(257,p 0x94a439ce1c318818c2)] ?_
  decide +kernel

theorem step142346 : Forces 17 181 17 [1,3,0,0,12,10,16,9,0,8,15,14,0,6,5,2] [] Required := by
  refine priced 14 [(1,p 0x10a0d6106ac735464c4a05a4e292612929134618830c2)] ?_
  decide +kernel

theorem step142347 : Forces 17 181 17 [1,3,0,0,12,10,0,9,16,8,15,14,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x42835841ab1cd51728e612729134618830c2),(666,p 0x35ad0e73891c318818c2)] ?_
  decide +kernel

theorem step142348 : Forces 17 181 17 [1,3,0,0,12,10,0,9,0,8,15,14,16,6,5,2] [] Required := by
  refine collision 10 12 12 16 29 ?_
  decide +kernel

theorem step112522 : Forces 17 181 16 [1,3,0,0,12,10,0,9,0,8,15,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step142343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142344⟩, step142345⟩, True.intro⟩, True.intro⟩, step142346⟩, True.intro⟩, step142347⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142348⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112523 : Forces 17 181 16 [1,3,0,0,12,10,0,9,0,8,0,14,15,6,5,2] [] Required := by
  refine priced 10000 [(148,p 0x8505a8c98941728e612728f34618830c2),(51,p 0x84d5a8c96941728e610728f34618830c2),(100,p 0x7cc5a8c96941724e610728f34518828c2),(244,p 0x74c5a8c96941524e610728f34518828c2),(99,p 0x74c5a8c96941524e610728f2c518828c2),(300,p 0x64c5a8b94941320e60e728d24418820c2),(191,p 0x325ad45494a088e730b24318818c2),(4,p 0x325ad45494a088e730b1c318818c2),(4,p 0xc96b50a4a488e730b1c318818c2),(144,p 0xc96b50a4a488e73091c318818c2),(78,p 0x5ad625290e73891c318818c2),(27,p 0xb5ac4a521ce71218c6)] ?_
  decide +kernel

theorem step89816 : Forces 17 181 15 [1,3,0,0,12,10,0,9,0,8,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step112517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112518⟩, step112519⟩, True.intro⟩, True.intro⟩, step112520⟩, True.intro⟩, step112521⟩, True.intro⟩, step112522⟩, True.intro⟩, step112523⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89817 : Forces 17 181 15 [1,3,0,0,12,10,0,9,0,8,0,0,14,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x2184e5a8c96941528e612728f34618830c2),(666,p 0xcae5ad45494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step71605 : Forces 17 181 14 [1,3,0,0,12,10,0,9,0,8,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89811⟩, step89812⟩, True.intro⟩, True.intro⟩, step89813⟩, True.intro⟩, step89814⟩, True.intro⟩, step89815⟩, step89816⟩, step89817⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53363 : Forces 17 181 13 [1,3,0,0,12,10,0,9,0,8,0,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71605
  decide +kernel

end Pure17L181
