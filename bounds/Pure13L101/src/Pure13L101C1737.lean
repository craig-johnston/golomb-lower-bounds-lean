import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8858 : Forces 13 101 7 [2,1,0,0,0,0,4,0,0,0,5,0] [6] Required := by
  refine priced 18 [(1,p 0x64c62ccb2c92839344f2c518828c2),(1,p 0x64c62ccb299283913cd24418820c2),(1,p 0x64c62cca6990838f34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step8859 : Forces 13 101 7 [2,1,6,0,0,0,4,0,0,0,5,0] [] Required := by
  refine priced 10 [(1,p 0x3263166594c941c89e58a41842082102),(1,p 0xc98c5995532507227962906)] ?_
  decide +kernel

theorem step8860 : Forces 13 101 7 [2,1,0,6,0,0,4,0,0,0,5,0] [] Required := by
  refine priced 10004 [(455,p 0x32631665964a41c9a241482c518828c2),(227,p 0x32631665954941c89e39482c518820c2),(227,p 0x32631665954941c89e394824418820c2),(455,p 0x3263166574c841c89a314824418820c2),(2727,p 0x6318)] ?_
  decide +kernel

theorem step8861 : Forces 13 101 7 [2,1,0,0,6,0,4,0,0,0,5,0] [] Required := by
  refine priced 10000 [(294,p 0x32631665964a41c992628f34518828c2),(294,p 0x3263166595c941c890628f2c518828c2),(294,p 0x3263166595c941c890628d2c518828c2),(589,p 0x3263166554c841c78e628b1c318818c2),(3823,p 0x6318)] ?_
  decide +kernel

theorem step8862 : Forces 13 101 7 [2,1,0,0,0,6,4,0,0,0,5,0] [] Required := by
  refine priced 9999 [(86,p 0x32631665964c41c620c65344818840c2),(29,p 0x32631665964c41c620c4d344818840c2),(86,p 0x32631665964c41c620c4cf3c718838c2),(891,p 0x3263166594c941c420c3cd24418820c2),(431,p 0x19318b329a6420e34b1c318818c2),(3621,p 0x6318)] ?_
  decide +kernel

theorem step8863 : Forces 13 101 7 [2,1,0,0,0,0,4,6,0,0,5,0] [] Required := by
  refine priced 10001 [(27,p 0x32631665931281893974d144818838c2),(110,p 0x32631665931281893974d134618830c2),(685,p 0x3263166592d2814939344f2c518828c2),(137,p 0x32631665525281293913cb24418820c2),(411,p 0x64c62cb92948f2c91c318818c2)] ?_
  decide +kernel

theorem step8864 : Forces 13 101 7 [2,1,0,0,0,0,4,0,6,0,5,0] [] Required := by
  refine priced 10001 [(435,p 0x32631664c524c9483934cf34618828c2),(217,p 0x32631664c524a9283933cd2c518820c2),(218,p 0x32631664c524a9283933cd24418820c2),(434,p 0x32631664c524992838f3cb24418818c2),(3479,p 0x6318)] ?_
  decide +kernel

theorem step8865 : Forces 13 101 7 [2,1,0,0,0,0,4,0,0,6,5,0] [] Required := by
  refine priced 10000 [(588,p 0x326316318a32c94839144f2c518820c2),(588,p 0x326316318a2ea9083913cd24418820c2),(589,p 0x326316318a2a890838f34b1c318818c2),(3529,p 0x6318)] ?_
  decide +kernel

theorem step19464 : Forces 13 101 8 [2,1,0,0,0,0,4,0,0,0,5,6] [7] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f2c518828c2),(1,p 0xcb299283913cd24418820c2),(1,p 0xca6990838f34b1c318818c2)] ?_
  decide +kernel

theorem step19465 : Forces 13 101 8 [2,1,7,0,0,0,4,0,0,0,5,6] [] Required := by
  refine priced 5 [(1,p 0x6574c941c89e58841842082102)] ?_
  decide +kernel

theorem step19466 : Forces 13 101 8 [2,1,0,7,0,0,4,0,0,0,5,6] [] Required := by
  refine priced 10000 [(667,p 0x6595ca41c9a239482c518828c2),(666,p 0x6574c941c89e314824418820c2)] ?_
  decide +kernel

theorem step19467 : Forces 13 101 8 [2,1,0,0,7,0,4,0,0,0,5,6] [] Required := by
  refine priced 10000 [(741,p 0x6595ca41c990628f2c518828c2),(370,p 0x6574c941c88e628b24418820c2),(370,p 0x65544841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step19468 : Forces 13 101 8 [2,1,0,0,0,7,4,0,0,0,5,6] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step19469 : Forces 13 101 8 [2,1,0,0,0,0,4,7,0,0,5,6] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step19470 : Forces 13 101 8 [2,1,0,0,0,0,4,0,7,0,5,6] [] Required := by
  refine priced 20 [(1,p 0x64c524b94839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0x64b52499283913cb24418818c2)] ?_
  decide +kernel

theorem step43618 : Forces 13 101 9 [2,1,0,0,0,0,4,0,0,7,5,6] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step43619 : Forces 13 101 9 [2,1,8,0,0,0,4,0,0,7,5,6] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step43620 : Forces 13 101 9 [2,1,0,8,0,0,4,0,0,7,5,6] [] Required := by
  refine priced 10000 [(667,p 0x195ca41c9a239482c518828c2),(666,p 0x174c941c89e314824418820c2)] ?_
  decide +kernel

theorem step43621 : Forces 13 101 9 [2,1,0,0,8,0,4,0,0,7,5,6] [] Required := by
  refine priced 9999 [(286,p 0x1964b41c990628f2c518828c2),(571,p 0x195ca41c890628f2c518828c2),(714,p 0x1544841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step43622 : Forces 13 101 9 [2,1,0,0,0,8,4,0,0,7,5,6] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step43623 : Forces 13 101 9 [2,1,0,0,0,0,4,8,0,7,5,6] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step43624 : Forces 13 101 9 [2,1,0,0,0,0,4,0,8,7,5,6] [] Required := by
  refine priced 18 [(1,p 0xc92839344f2c518828c2),(1,p 0x99283913cd24418820c2),(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step19471 : Forces 13 101 8 [2,1,0,0,0,0,4,0,0,7,5,6] [] Required := by
  refine splitGap ?_ step43618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43619⟩, step43620⟩, step43621⟩, step43622⟩, True.intro⟩, step43623⟩, step43624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8866 : Forces 13 101 7 [2,1,0,0,0,0,4,0,0,0,5,6] [] Required := by
  refine splitGap ?_ step19464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19465⟩, step19466⟩, step19467⟩, step19468⟩, True.intro⟩, step19469⟩, step19470⟩, step19471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3354 : Forces 13 101 6 [2,1,0,0,0,0,4,0,0,0,5,0] [] Required := by
  refine splitGap ?_ step8858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8859⟩, step8860⟩, step8861⟩, step8862⟩, True.intro⟩, step8863⟩, step8864⟩, step8865⟩, True.intro⟩, step8866⟩
  decide +kernel

theorem step8867 : Forces 13 101 7 [2,1,0,0,0,0,4,0,0,0,0,5] [6] Required := by
  refine priced 18 [(1,p 0x32cb2c92839344f2c518828c2),(1,p 0x32cb299283913cd24418820c2),(1,p 0x32ca6990838f34b1c318818c2)] ?_
  decide +kernel

theorem step8868 : Forces 13 101 7 [2,1,6,0,0,0,4,0,0,0,0,5] [] Required := by
  refine priced 9997 [(9,p 0x196595ca41c9a678e41872083902),(478,p 0x196595ca41c89e68a41852082902),(64,p 0x196595ca41c89e58a41852082902),(193,p 0x196594c941c89e58a41852082902),(285,p 0x196594c941c89e58841842082102),(193,p 0x196574c941c89e58841842082102),(1103,p 0x1955344841c79a2108),(101,p 0x5ca528294a)] ?_
  decide +kernel

theorem step8869 : Forces 13 101 7 [2,1,0,6,0,0,4,0,0,0,0,5] [] Required := by
  refine priced 10000 [(667,p 0x196595ca41c9a239482c518828c2),(666,p 0x196574c941c89e314824418820c2)] ?_
  decide +kernel

theorem step19472 : Forces 13 101 8 [2,1,0,0,6,0,4,0,0,0,0,5] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c990628f2c518828c2),(1,p 0x196594c941c88e628d24418820c2),(1,p 0x196534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step19473 : Forces 13 101 8 [2,1,7,0,6,0,4,0,0,0,0,5] [] Required := by
  refine priced 10000 [(119,p 0xcb2cb2620e54931478e41872083902),(476,p 0xcb2caa520e44831468a41852082902),(476,p 0xcb2ba64a0e44731458a41842082102),(239,p 0x65955321071e398a2c420c2104),(1309,p 0x6554c8420318c)] ?_
  decide +kernel

theorem step19474 : Forces 13 101 8 [2,1,0,7,6,0,4,0,0,0,0,5] [] Required := by
  refine priced 10002 [(95,p 0xcb2cb2620e54931449883c718838c2),(572,p 0xcb2cb24a0e4c831439882c518828c2),(381,p 0xcb2caa4a0e44831439882c518828c2),(952,p 0x2e5294)] ?_
  decide +kernel

theorem step19475 : Forces 13 101 8 [2,1,0,0,6,7,4,0,0,0,0,5] [] Required := by
  refine priced 4998 [(128,p 0xcb2cb2620e2d061482913c718838c2),(385,p 0x659653250710830d24418820c2),(256,p 0x32ca6990838b1c318818c2)] ?_
  decide +kernel

theorem step19476 : Forces 13 101 8 [2,1,0,0,6,0,4,7,0,0,0,5] [] Required := by
  refine priced 9999 [(833,p 0xcb2c96940a49c990628f2c518828c2),(834,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step19477 : Forces 13 101 8 [2,1,0,0,6,0,4,0,7,0,0,5] [] Required := by
  refine priced 10003 [(373,p 0xcb262925ca41c990628f2c518828c2),(523,p 0xcb2629254a41c990628f2c518828c2),(74,p 0xcb262924c941c78e628b24418818c2),(373,p 0xcb25a924c841c78e628b1c318818c2),(150,p 0xc94a508420318c1c318818c2)] ?_
  decide +kernel

theorem step19478 : Forces 13 101 8 [2,1,0,0,6,0,4,0,0,7,0,5] [] Required := by
  refine priced 9998 [(93,p 0xc98b51964c41ca9462913c718838c2),(374,p 0xc98b5195ca41c990628f2c518828c2),(374,p 0xc98b51954a41c890628d2c518828c2),(94,p 0xc98b5174c841c78e628b24418818c2),(467,p 0xc98b5154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step43625 : Forces 13 101 9 [2,1,0,0,6,0,4,0,0,0,7,5] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step43626 : Forces 13 101 9 [2,1,8,0,6,0,4,0,0,0,7,5] [] Required := by
  refine priced 10001 [(556,p 0x32caa520e44831478a41852082902),(555,p 0x32ba64a0e44731458a41852082902),(2778,p 0x154c8420318c)] ?_
  decide +kernel

theorem step43627 : Forces 13 101 9 [2,1,0,8,6,0,4,0,0,0,7,5] [] Required := by
  refine priced 10002 [(175,p 0x32cb2520e4c8314418834618830c2),(527,p 0x32cb24a0e4c831439882c518828c2),(175,p 0x32cae4a0e4c831439882c518828c2),(176,p 0x32caa4a0e44731439882c518828c2),(175,p 0xa528318c)] ?_
  decide +kernel

theorem step43628 : Forces 13 101 9 [2,1,0,0,6,8,4,0,0,0,7,5] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step43629 : Forces 13 101 9 [2,1,0,0,6,0,4,8,0,0,7,5] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step43630 : Forces 13 101 9 [2,1,0,0,6,0,4,0,8,0,7,5] [] Required := by
  refine priced 9998 [(385,p 0x3262925ca41c990628f2c518828c2),(384,p 0x32629254a41c990628f2c518828c2),(385,p 0x325a924c941c78e628b24418818c2),(384,p 0x3252924c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step43631 : Forces 13 101 9 [2,1,0,0,6,0,4,0,0,8,7,5] [] Required := by
  refine priced 9999 [(286,p 0x1964b41c990628f2c518828c2),(571,p 0x195ca41c890628f2c518828c2),(714,p 0x1544841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step19479 : Forces 13 101 8 [2,1,0,0,6,0,4,0,0,0,7,5] [] Required := by
  refine splitGap ?_ step43625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43626⟩, step43627⟩, True.intro⟩, step43628⟩, True.intro⟩, step43629⟩, step43630⟩, step43631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8870 : Forces 13 101 7 [2,1,0,0,6,0,4,0,0,0,0,5] [] Required := by
  refine splitGap ?_ step19472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19473⟩, step19474⟩, True.intro⟩, step19475⟩, True.intro⟩, step19476⟩, step19477⟩, step19478⟩, step19479⟩, True.intro⟩
  decide +kernel

theorem step8871 : Forces 13 101 7 [2,1,0,0,0,6,4,0,0,0,0,5] [] Required := by
  refine priced 10003 [(139,p 0x1965964c41c5a0c4d13c718838c2),(139,p 0x1965954941c4a0c44f24418820c2),(555,p 0x196594c941c420c3cd24418820c2),(417,p 0x196574c941c420c3cd24418820c2),(417,p 0x196554c841c420c3cb1c318818c2)] ?_
  decide +kernel

theorem step8872 : Forces 13 101 7 [2,1,0,0,0,0,4,6,0,0,0,5] [] Required := by
  refine priced 9999 [(952,p 0x196592d2814939344f2c518828c2),(477,p 0x32c9294912c91c318818c2)] ?_
  decide +kernel

theorem step19480 : Forces 13 101 8 [2,1,0,0,0,0,4,0,6,0,0,5] [7] Required := by
  refine priced 18 [(1,p 0x1964c524c92839344f2c518828c2),(1,p 0x1964c52499283913cd24418820c2),(1,p 0x64c528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step19481 : Forces 13 101 8 [2,1,7,0,0,0,4,0,6,0,0,5] [] Required := by
  refine priced 9999 [(588,p 0xcb2629254a41c9a278a41852082902),(588,p 0xcb25a924c941c79e58841842082102),(589,p 0xcae52924c841c7962108),(588,p 0xc94a5084207962108),(588,p 0xb5ac294a)] ?_
  decide +kernel

theorem step19482 : Forces 13 101 8 [2,1,0,7,0,0,4,0,6,0,0,5] [] Required := by
  refine priced 10000 [(667,p 0xcb2629264941c9a239482c518828c2),(666,p 0xcb262924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step19483 : Forces 13 101 8 [2,1,0,0,7,0,4,0,6,0,0,5] [] Required := by
  refine priced 10003 [(373,p 0xcb262925ca41c990628f2c518828c2),(523,p 0xcb2629254a41c990628f2c518828c2),(74,p 0xcb262924c941c78e628b24418818c2),(373,p 0xcb25a924c841c78e628b1c318818c2),(150,p 0xc94a508420318c1c318818c2)] ?_
  decide +kernel

theorem step19484 : Forces 13 101 8 [2,1,0,0,0,7,4,0,6,0,0,5] [] Required := by
  refine priced 9996 [(261,p 0xcb2629264c41c620c5513c718838c2),(915,p 0xcb262924c941c420c3cd24418820c2),(66,p 0xcae52924c941c420c3c91c318818c2),(131,p 0xc94a508420314a1c318818c2)] ?_
  decide +kernel

theorem step19485 : Forces 13 101 8 [2,1,0,0,0,0,4,7,6,0,0,5] [] Required := by
  refine priced 9999 [(465,p 0xcb26292314816a3954cf2c518828c2),(465,p 0x659314918a41344f2c518828c2),(233,p 0xc94a5112c91c318818c2)] ?_
  decide +kernel

theorem step19486 : Forces 13 101 8 [2,1,0,0,0,0,4,0,6,7,0,5] [] Required := by
  refine priced 10002 [(833,p 0xc98b50c5a4a9483913cd24418820c2),(834,p 0xc98b50c5a4a92838f3cd24418820c2),(833,p 0x1a294a)] ?_
  decide +kernel

theorem step43632 : Forces 13 101 9 [2,1,0,0,0,0,4,0,6,0,7,5] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step43633 : Forces 13 101 9 [2,1,8,0,0,0,4,0,6,0,7,5] [] Required := by
  refine priced 5 [(1,p 0x325a924c941c89e58841842082102)] ?_
  decide +kernel

theorem step43634 : Forces 13 101 9 [2,1,0,8,0,0,4,0,6,0,7,5] [] Required := by
  refine priced 10000 [(667,p 0x3262925ca41c9a239482c518828c2),(666,p 0x3262924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step43635 : Forces 13 101 9 [2,1,0,0,8,0,4,0,6,0,7,5] [] Required := by
  refine priced 10000 [(741,p 0x32629254a41c990628f2c518828c2),(370,p 0x3262924c941c88e628b24418820c2),(370,p 0x325a924c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step43636 : Forces 13 101 9 [2,1,0,0,0,8,4,0,6,0,7,5] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step43637 : Forces 13 101 9 [2,1,0,0,0,0,4,8,6,0,7,5] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step43638 : Forces 13 101 9 [2,1,0,0,0,0,4,0,6,8,7,5] [] Required := by
  refine priced 9999 [(219,p 0xc9883954cf2c518828c2),(88,p 0xb9483913cd2c518828c2),(1053,p 0x99283913cd24418820c2),(87,p 0x992838f3cb24418820c2),(132,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step19487 : Forces 13 101 8 [2,1,0,0,0,0,4,0,6,0,7,5] [] Required := by
  refine splitGap ?_ step43632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43633⟩, step43634⟩, step43635⟩, step43636⟩, True.intro⟩, step43637⟩, True.intro⟩, step43638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8873 : Forces 13 101 7 [2,1,0,0,0,0,4,0,6,0,0,5] [] Required := by
  refine splitGap ?_ step19480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19481⟩, step19482⟩, step19483⟩, step19484⟩, True.intro⟩, step19485⟩, True.intro⟩, step19486⟩, step19487⟩, True.intro⟩
  decide +kernel

theorem step19488 : Forces 13 101 8 [2,1,0,0,0,0,4,0,0,6,0,5] [7] Required := by
  refine priced 18 [(1,p 0x19316a32c92839344f2c518828c2),(1,p 0x19316a3299283913cd24418820c2),(1,p 0x19316a26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step19489 : Forces 13 101 8 [2,1,7,0,0,0,4,0,0,6,0,5] [] Required := by
  refine priced 9999 [(213,p 0xc98b51954a41c9a268c41852082902),(425,p 0xc98b51954a41c89e68a41852082902),(319,p 0xc98b51954a41c89e58a41842082102),(1064,p 0x3262d455121071e6922106),(745,p 0x21081a294a)] ?_
  decide +kernel

theorem step19490 : Forces 13 101 8 [2,1,0,7,0,0,4,0,0,6,0,5] [] Required := by
  refine priced 10001 [(667,p 0xc98b5195ca41c9a239482c518828c2),(166,p 0xc98b51954941c89e314824418820c2),(167,p 0xc98b51754941c89e314824418820c2),(167,p 0xc98b5174c941c89e314824418820c2),(166,p 0xc98b51544841c89e314824418820c2)] ?_
  decide +kernel

theorem step19491 : Forces 13 101 8 [2,1,0,0,7,0,4,0,0,6,0,5] [] Required := by
  refine priced 10003 [(400,p 0xc98b51964b41c990628f2c518828c2),(467,p 0xc98b51954a41c890628f2c518828c2),(600,p 0xc98b51544841c78e628b1c318818c2),(133,p 0x3262d455121070e63091c318818c2)] ?_
  decide +kernel

theorem step19492 : Forces 13 101 8 [2,1,0,0,0,7,4,0,0,6,0,5] [] Required := by
  refine priced 10006 [(56,p 0xc98b51964c41c620c5513c718838c2),(666,p 0xc98b51954941c420c44f24418820c2),(445,p 0xc98b5194c941c420c3cd24418820c2),(222,p 0xc98b5174c841c420c3cd24418820c2),(167,p 0xc98b51544841c420c3c91c318818c2),(222,p 0xc98b51544841c420c3491c318818c2)] ?_
  decide +kernel

theorem step19493 : Forces 13 101 8 [2,1,0,0,0,0,4,7,0,6,0,5] [] Required := by
  refine priced 9999 [(392,p 0xc98b51931281693934512c518828c2),(392,p 0xc98b5192d2814939344f2c518828c2),(196,p 0xc98b51525281293913cb24418820c2),(196,p 0x19316a12949134b1c318818c2),(393,p 0x19316a12948f2c91c318818c2)] ?_
  decide +kernel

theorem step19494 : Forces 13 101 8 [2,1,0,0,0,0,4,0,7,6,0,5] [] Required := by
  refine priced 10002 [(833,p 0xc98b50c5a4a9483913cd24418820c2),(834,p 0xc98b50c5a4a92838f3cd24418820c2),(833,p 0x1a294a)] ?_
  decide +kernel

theorem step43639 : Forces 13 101 9 [2,1,0,0,0,0,4,0,0,6,7,5] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step43640 : Forces 13 101 9 [2,1,8,0,0,0,4,0,0,6,7,5] [] Required := by
  refine priced 10003 [(385,p 0x1964a41c8a268a41842082102),(1153,p 0x65121071e6962106),(1539,p 0x4c84206962108),(2308,p 0x84206962108)] ?_
  decide +kernel

theorem step90666 : Forces 13 101 10 [2,1,0,8,0,0,4,0,0,6,7,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step90667 : Forces 13 101 10 [2,1,9,8,0,0,4,0,0,6,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step90668 : Forces 13 101 10 [2,1,0,8,9,0,4,0,0,6,7,5] [] Required := by
  refine priced 8 [(1,p 0xcaa520e44831439882c518820c2)] ?_
  decide +kernel

theorem step90669 : Forces 13 101 10 [2,1,0,8,0,9,4,0,0,6,7,5] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step90670 : Forces 13 101 10 [2,1,0,8,0,0,4,9,0,6,7,5] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step90671 : Forces 13 101 10 [2,1,0,8,0,0,4,0,9,6,7,5] [] Required := by
  refine priced 33 [(1,p 0x64c41c9a239482c518828c2),(4,p 0x4c941c89e314824418820c2)] ?_
  decide +kernel

theorem step43641 : Forces 13 101 9 [2,1,0,8,0,0,4,0,0,6,7,5] [] Required := by
  refine splitGap ?_ step90666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90667⟩, True.intro⟩, step90668⟩, step90669⟩, True.intro⟩, step90670⟩, step90671⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43642 : Forces 13 101 9 [2,1,0,0,8,0,4,0,0,6,7,5] [] Required := by
  refine priced 10002 [(256,p 0x1964b41c990628f2c518828c2),(599,p 0x195ca41c890628f2c518828c2),(683,p 0x1544841c78e628b1c318818c2),(86,p 0x55121070e63091c318818c2)] ?_
  decide +kernel

theorem step43643 : Forces 13 101 9 [2,1,0,0,0,8,4,0,0,6,7,5] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step43644 : Forces 13 101 9 [2,1,0,0,0,0,4,8,0,6,7,5] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step43645 : Forces 13 101 9 [2,1,0,0,0,0,4,0,8,6,7,5] [] Required := by
  refine priced 9999 [(219,p 0xc9883954cf2c518828c2),(88,p 0xb9483913cd2c518828c2),(1053,p 0x99283913cd24418820c2),(87,p 0x992838f3cb24418820c2),(132,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step19495 : Forces 13 101 8 [2,1,0,0,0,0,4,0,0,6,7,5] [] Required := by
  refine splitGap ?_ step43639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43640⟩, step43641⟩, step43642⟩, step43643⟩, True.intro⟩, step43644⟩, step43645⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8874 : Forces 13 101 7 [2,1,0,0,0,0,4,0,0,6,0,5] [] Required := by
  refine splitGap ?_ step19488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19489⟩, step19490⟩, step19491⟩, step19492⟩, True.intro⟩, step19493⟩, step19494⟩, True.intro⟩, step19495⟩, True.intro⟩
  decide +kernel

end Pure13L101
