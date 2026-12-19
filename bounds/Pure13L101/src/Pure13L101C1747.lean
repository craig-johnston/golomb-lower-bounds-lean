import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8939 : Forces 13 101 7 [2,1,0,0,0,0,5,0,0,0,4,0] [6] Required := by
  refine priced 18 [(1,p 0x64c62ccb2c92839344f2c518828c2),(1,p 0x64c62ccb299283913cd24418820c2),(1,p 0x64c62cca6990838f34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step8940 : Forces 13 101 7 [2,1,6,0,0,0,5,0,0,0,4,0] [] Required := by
  refine priced 10 [(1,p 0x3263166594c941c89e58a41842082102),(1,p 0xc98c5995532507227962906)] ?_
  decide +kernel

theorem step8941 : Forces 13 101 7 [2,1,0,6,0,0,5,0,0,0,4,0] [] Required := by
  refine priced 10004 [(455,p 0x32631665964a41c9a241482c518828c2),(227,p 0x32631665954941c89e39482c518820c2),(227,p 0x32631665954941c89e394824418820c2),(455,p 0x3263166574c841c89a314824418820c2),(2727,p 0x6318)] ?_
  decide +kernel

theorem step8942 : Forces 13 101 7 [2,1,0,0,6,0,5,0,0,0,4,0] [] Required := by
  refine priced 10000 [(294,p 0x32631665964a41c992628f34518828c2),(294,p 0x3263166595c941c890628f2c518828c2),(294,p 0x3263166595c941c890628d2c518828c2),(589,p 0x3263166554c841c78e628b1c318818c2),(3823,p 0x6318)] ?_
  decide +kernel

theorem step8943 : Forces 13 101 7 [2,1,0,0,0,6,5,0,0,0,4,0] [] Required := by
  refine priced 10006 [(152,p 0x32631665964b41c520c4d13c718838c2),(454,p 0x3263166594c941c4a0c44d24418820c2),(227,p 0x3263166594c941c420c3cd24418820c2),(455,p 0x3263166574c941c420c3cd24418820c2),(227,p 0x3263166574c841c420c3cb1c318818c2),(76,p 0x19318b329a6420e34b1c318818c2),(454,p 0xc6305294)] ?_
  decide +kernel

theorem step8944 : Forces 13 101 7 [2,1,0,0,0,0,5,6,0,0,4,0] [] Required := by
  refine priced 10001 [(27,p 0x32631665931281893974d144818838c2),(110,p 0x32631665931281893974d134618830c2),(685,p 0x3263166592d2814939344f2c518828c2),(137,p 0x32631665525281293913cb24418820c2),(411,p 0x64c62cb92948f2c91c318818c2)] ?_
  decide +kernel

theorem step8945 : Forces 13 101 7 [2,1,0,0,0,0,5,0,6,0,4,0] [] Required := by
  refine priced 10001 [(435,p 0x32631664c524c9483934cf34618828c2),(217,p 0x32631664c524a9283933cd2c518820c2),(218,p 0x32631664c524a9283933cd24418820c2),(434,p 0x32631664c524992838f3cb24418818c2),(3479,p 0x6318)] ?_
  decide +kernel

theorem step8946 : Forces 13 101 7 [2,1,0,0,0,0,5,0,0,6,4,0] [] Required := by
  refine priced 10000 [(588,p 0x326316318a32c94839144f2c518820c2),(588,p 0x326316318a2ea9083913cd24418820c2),(589,p 0x326316318a2a890838f34b1c318818c2),(3529,p 0x6318)] ?_
  decide +kernel

theorem step19624 : Forces 13 101 8 [2,1,0,0,0,0,5,0,0,0,4,6] [7] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f2c518828c2),(1,p 0xcb299283913cd24418820c2),(1,p 0xca6990838f34b1c318818c2)] ?_
  decide +kernel

theorem step19625 : Forces 13 101 8 [2,1,7,0,0,0,5,0,0,0,4,6] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

theorem step43919 : Forces 13 101 9 [2,1,0,7,0,0,5,0,0,0,4,6] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step43920 : Forces 13 101 9 [2,1,8,7,0,0,5,0,0,0,4,6] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4d11ca40a51852882942),(1,p 0x6594c941c89e3148),(1,p 0x6534c841c79a2948)] ?_
  decide +kernel

theorem step43921 : Forces 13 101 9 [2,1,0,7,8,0,5,0,0,0,4,6] [] Required := by
  refine priced 51 [(4,p 0x32cae520e4c831439882c518828c2),(1,p 0x32ca64a0e44831439882c518828c2),(1,p 0x32ba64a0e447314398824418820c2)] ?_
  decide +kernel

theorem step43922 : Forces 13 101 9 [2,1,0,7,0,8,5,0,0,0,4,6] [] Required := by
  refine priced 10002 [(278,p 0x32cb25a0e290622414834618830c2),(555,p 0x32caa4a0e21061e394824418820c2),(417,p 0x32ba64a0e21061e314824418820c2),(139,p 0x32aa6420e21061e314824418820c2),(139,p 0xa5284210)] ?_
  decide +kernel

theorem step43923 : Forces 13 101 9 [2,1,0,7,0,0,5,8,0,0,4,6] [] Required := by
  refine priced 10000 [(667,p 0x32c96940a49c9a239482c518828c2),(666,p 0x32b92940949c89e314824418820c2)] ?_
  decide +kernel

theorem step43924 : Forces 13 101 9 [2,1,0,7,0,0,5,0,8,0,4,6] [] Required := by
  refine priced 9999 [(492,p 0x3262925ca41c9a239482c518828c2),(164,p 0x3262925ca41c99e39482c518820c2),(164,p 0x32629254941c99e39482c518820c2),(491,p 0x3262924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step91044 : Forces 13 101 10 [2,1,0,7,0,0,5,0,0,8,4,6] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step91045 : Forces 13 101 10 [2,1,9,7,0,0,5,0,0,8,4,6] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step91046 : Forces 13 101 10 [2,1,0,7,9,0,5,0,0,8,4,6] [] Required := by
  refine priced 9997 [(952,p 0xcae520e44831439882c518828c2),(238,p 0xba6420e447314318824418820c2),(477,p 0x4c8420318c),(476,p 0x318c)] ?_
  decide +kernel

theorem step91047 : Forces 13 101 10 [2,1,0,7,0,9,5,0,0,8,4,6] [] Required := by
  refine priced 10002 [(1667,p 0xca64a0e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step91048 : Forces 13 101 10 [2,1,0,7,0,0,5,9,0,8,4,6] [] Required := by
  refine priced 10003 [(278,p 0xc98940b49c9a241482c518828c2),(278,p 0xc96940a49c8a239482c518828c2),(833,p 0xb92940949c89e314824418820c2)] ?_
  decide +kernel

theorem step91049 : Forces 13 101 10 [2,1,0,7,0,0,5,0,9,8,4,6] [] Required := by
  refine priced 10001 [(278,p 0x64b41c9a239482c518828c2),(92,p 0x5ca41c89e39482c518828c2),(278,p 0x5ca41c89e39482c518820c2),(741,p 0x4c941c89e314824418820c2),(463,p 0x1a294a)] ?_
  decide +kernel

theorem step43925 : Forces 13 101 9 [2,1,0,7,0,0,5,0,0,8,4,6] [] Required := by
  refine splitGap ?_ step91044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91045⟩, True.intro⟩, step91046⟩, step91047⟩, True.intro⟩, step91048⟩, step91049⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19626 : Forces 13 101 8 [2,1,0,7,0,0,5,0,0,0,4,6] [] Required := by
  refine splitGap ?_ step43919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43920⟩, True.intro⟩, step43921⟩, step43922⟩, True.intro⟩, step43923⟩, step43924⟩, step43925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43926 : Forces 13 101 9 [2,1,0,0,7,0,5,0,0,0,4,6] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step43927 : Forces 13 101 9 [2,1,8,0,7,0,5,0,0,0,4,6] [] Required := by
  refine priced 10001 [(556,p 0x32caa520e44831478a41852082902),(555,p 0x32ba64a0e44731458a41852082902),(2778,p 0x154c8420318c)] ?_
  decide +kernel

theorem step43928 : Forces 13 101 9 [2,1,0,8,7,0,5,0,0,0,4,6] [] Required := by
  refine priced 51 [(4,p 0x32cae520e4c831439882c518828c2),(1,p 0x32ca64a0e44831439882c518828c2),(1,p 0x32ba64a0e447314398824418820c2)] ?_
  decide +kernel

theorem step43929 : Forces 13 101 9 [2,1,0,0,7,8,5,0,0,0,4,6] [] Required := by
  refine priced 33 [(1,p 0x32cb2620e29061282913c718838c2),(1,p 0x32caa4a0e250610828f2c518828c2),(3,p 0xcaa990838b1c318818c2),(1,p 0x2a4a52)] ?_
  decide +kernel

theorem step43930 : Forces 13 101 9 [2,1,0,0,7,0,5,8,0,0,4,6] [] Required := by
  refine priced 9999 [(833,p 0x32c96940a49c990628f2c518828c2),(834,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step91050 : Forces 13 101 10 [2,1,0,0,7,0,5,0,8,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step91051 : Forces 13 101 10 [2,1,9,0,7,0,5,0,8,0,4,6] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step91052 : Forces 13 101 10 [2,1,0,9,7,0,5,0,8,0,4,6] [] Required := by
  refine priced 10000 [(667,p 0x1931492e520e4c831439882c518828c2),(666,p 0x193149264a0e447314318824418820c2)] ?_
  decide +kernel

theorem step235374 : Forces 13 101 12 [2,1,0,0,7,9,5,0,8,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step235375 : Forces 13 101 12 [2,1,11,0,7,9,5,0,8,0,4,6] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step235376 : Forces 13 101 12 [2,1,0,11,7,9,5,0,8,0,4,6] [] Required := by
  refine priced 4999 [(77,p 0xc98a499310718830b4144a083c718838c2),(51,p 0xc98a4992d071483094144a083c718838c2),(513,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step235377 : Forces 13 101 12 [2,1,0,0,7,9,5,11,8,0,4,6] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step235378 : Forces 13 101 12 [2,1,0,0,7,9,5,0,8,11,4,6] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step154184 : Forces 13 101 11 [2,1,0,0,7,9,5,0,8,0,4,6] [] Required := by
  refine splitGap ?_ step235374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235375⟩, step235376⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235377⟩, True.intro⟩, step235378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91053 : Forces 13 101 10 [2,1,0,0,7,9,5,0,8,0,4,6] [] Required := by
  refine advance 10 12 ?_ step154184
  decide +kernel

theorem step91054 : Forces 13 101 10 [2,1,0,0,7,0,5,9,8,0,4,6] [] Required := by
  refine priced 10002 [(103,p 0x19314918a40c51cb9462913c718838c2),(516,p 0x19314918a40b51c992628f2c518828c2),(309,p 0xc98a48c520990628f2c518828c2)] ?_
  decide +kernel

theorem step91055 : Forces 13 101 10 [2,1,0,0,7,0,5,0,8,9,4,6] [] Required := by
  refine priced 10001 [(417,p 0x5ca41c990628f2c518828c2),(416,p 0x5ca41c88e628f2c518828c2),(834,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step43931 : Forces 13 101 9 [2,1,0,0,7,0,5,0,8,0,4,6] [] Required := by
  refine splitGap ?_ step91050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91051⟩, step91052⟩, True.intro⟩, step91053⟩, True.intro⟩, step91054⟩, True.intro⟩, step91055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43932 : Forces 13 101 9 [2,1,0,0,7,0,5,0,0,8,4,6] [] Required := by
  refine priced 10004 [(152,p 0x1964b41c990628f2c518828c2),(606,p 0x195ca41c890628f2c518828c2),(303,p 0x174c841c78e628b1c318818c2),(757,p 0x1544841c78c628b1c318818c2),(303,p 0x1084063182108)] ?_
  decide +kernel

theorem step19627 : Forces 13 101 8 [2,1,0,0,7,0,5,0,0,0,4,6] [] Required := by
  refine splitGap ?_ step43926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43927⟩, step43928⟩, True.intro⟩, step43929⟩, True.intro⟩, step43930⟩, step43931⟩, step43932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43933 : Forces 13 101 9 [2,1,0,0,0,7,5,0,0,0,4,6] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step43934 : Forces 13 101 9 [2,1,8,0,0,7,5,0,0,0,4,6] [] Required := by
  refine priced 10000 [(1333,p 0x32ca64a0e21061e68841842082102),(667,p 0x194d321071a2908),(667,p 0x4d121071a2108)] ?_
  decide +kernel

theorem step43935 : Forces 13 101 9 [2,1,0,8,0,7,5,0,0,0,4,6] [] Required := by
  refine priced 10002 [(278,p 0x32cb25a0e290622414834618830c2),(555,p 0x32caa4a0e21061e394824418820c2),(417,p 0x32ba64a0e21061e314824418820c2),(139,p 0x32aa6420e21061e314824418820c2),(139,p 0xa5284210)] ?_
  decide +kernel

theorem step43936 : Forces 13 101 9 [2,1,0,0,8,7,5,0,0,0,4,6] [] Required := by
  refine priced 33 [(1,p 0x32cb2620e29061282913c718838c2),(1,p 0x32caa4a0e250610828f2c518828c2),(3,p 0xcaa990838b1c318818c2),(1,p 0x2a4a52)] ?_
  decide +kernel

theorem step43937 : Forces 13 101 9 [2,1,0,0,0,7,5,8,0,0,4,6] [] Required := by
  refine priced 10004 [(152,p 0x32c98940b49c5a4c4d134618830c2),(606,p 0x32b94940949c4a4c44d24418820c2),(454,p 0x195c94a04a4e3cd24418820c2),(606,p 0xca64a5034b1c318818c2),(303,p 0xa5282108)] ?_
  decide +kernel

theorem step43938 : Forces 13 101 9 [2,1,0,0,0,7,5,0,8,0,4,6] [] Required := by
  refine priced 9997 [(208,p 0x32629264c41c5a0c4d13c718838c2),(334,p 0x3262924c941c4a0c44d24418820c2),(666,p 0x3262924c941c420c3cd24418820c2),(167,p 0x325a924c841c420c3cb1c318818c2),(125,p 0xb52842103491c318818c2)] ?_
  decide +kernel

theorem step43939 : Forces 13 101 9 [2,1,0,0,0,7,5,0,0,8,4,6] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step19628 : Forces 13 101 8 [2,1,0,0,0,7,5,0,0,0,4,6] [] Required := by
  refine splitGap ?_ step43933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43934⟩, step43935⟩, step43936⟩, True.intro⟩, True.intro⟩, step43937⟩, step43938⟩, step43939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43940 : Forces 13 101 9 [2,1,0,0,0,0,5,7,0,0,4,6] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step43941 : Forces 13 101 9 [2,1,8,0,0,0,5,7,0,0,4,6] [] Required := by
  refine priced 5 [(1,p 0x32b92940949c89e58841842082102)] ?_
  decide +kernel

theorem step43942 : Forces 13 101 9 [2,1,0,8,0,0,5,7,0,0,4,6] [] Required := by
  refine priced 10000 [(370,p 0x32c98940b49c9a241482c518828c2),(186,p 0x32c96940a49c8a239482c518828c2),(740,p 0x32b92940949c89e314824418820c2),(185,p 0x6494a479629481c318818c2)] ?_
  decide +kernel

theorem step43943 : Forces 13 101 9 [2,1,0,0,8,0,5,7,0,0,4,6] [] Required := by
  refine priced 9999 [(833,p 0x32c96940a49c990628f2c518828c2),(834,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step43944 : Forces 13 101 9 [2,1,0,0,0,8,5,7,0,0,4,6] [] Required := by
  refine priced 10004 [(152,p 0x32c98940b49c5a4c4d134618830c2),(606,p 0x32b94940949c4a4c44d24418820c2),(454,p 0x195c94a04a4e3cd24418820c2),(606,p 0xca64a5034b1c318818c2),(303,p 0xa5282108)] ?_
  decide +kernel

theorem step43945 : Forces 13 101 9 [2,1,0,0,0,0,5,7,8,0,4,6] [] Required := by
  refine priced 10000 [(667,p 0x19314918a41344f2c518828c2),(666,p 0x192d4914a4133cb24418820c2)] ?_
  decide +kernel

theorem step43946 : Forces 13 101 9 [2,1,0,0,0,0,5,7,0,8,4,6] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step19629 : Forces 13 101 8 [2,1,0,0,0,0,5,7,0,0,4,6] [] Required := by
  refine splitGap ?_ step43940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43941⟩, step43942⟩, step43943⟩, step43944⟩, True.intro⟩, True.intro⟩, step43945⟩, step43946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43947 : Forces 13 101 9 [2,1,0,0,0,0,5,0,7,0,4,6] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step43948 : Forces 13 101 9 [2,1,8,0,0,0,5,0,7,0,4,6] [] Required := by
  refine priced 20 [(1,p 0x32629254941c99e68a41852082902),(1,p 0x32629254941c99e68841842082102),(1,p 0x3262924c941c89e58841842082102),(1,p 0x21081a294a)] ?_
  decide +kernel

theorem step43949 : Forces 13 101 9 [2,1,0,8,0,0,5,0,7,0,4,6] [] Required := by
  refine priced 9999 [(492,p 0x3262925ca41c9a239482c518828c2),(164,p 0x3262925ca41c99e39482c518820c2),(164,p 0x32629254941c99e39482c518820c2),(491,p 0x3262924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step91056 : Forces 13 101 10 [2,1,0,0,8,0,5,0,7,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step91057 : Forces 13 101 10 [2,1,9,0,8,0,5,0,7,0,4,6] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step91058 : Forces 13 101 10 [2,1,0,9,8,0,5,0,7,0,4,6] [] Required := by
  refine priced 10000 [(667,p 0x1931492e520e4c831439882c518828c2),(666,p 0x193149264a0e447314318824418820c2)] ?_
  decide +kernel

theorem step235379 : Forces 13 101 12 [2,1,0,0,8,9,5,0,7,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step235380 : Forces 13 101 12 [2,1,11,0,8,9,5,0,7,0,4,6] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step235381 : Forces 13 101 12 [2,1,0,11,8,9,5,0,7,0,4,6] [] Required := by
  refine priced 4999 [(77,p 0xc98a499310718830b4144a083c718838c2),(51,p 0xc98a4992d071483094144a083c718838c2),(513,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step235382 : Forces 13 101 12 [2,1,0,0,8,9,5,11,7,0,4,6] [] Required := by
  refine priced 10000 [(294,p 0x326292314814a38f34518828c2),(294,p 0x19314916a40f2c518828c2),(294,p 0x19314916a40d2c518828c2),(589,p 0xc94a48b1c318818c2)] ?_
  decide +kernel

theorem step235383 : Forces 13 101 12 [2,1,0,0,8,9,5,0,7,11,4,6] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step154185 : Forces 13 101 11 [2,1,0,0,8,9,5,0,7,0,4,6] [] Required := by
  refine splitGap ?_ step235379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235380⟩, step235381⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235382⟩, True.intro⟩, step235383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91059 : Forces 13 101 10 [2,1,0,0,8,9,5,0,7,0,4,6] [] Required := by
  refine advance 10 12 ?_ step154185
  decide +kernel

theorem step91060 : Forces 13 101 10 [2,1,0,0,8,0,5,9,7,0,4,6] [] Required := by
  refine priced 10002 [(103,p 0x19314918a40c51cb9462913c718838c2),(516,p 0x19314918a40b51c992628f2c518828c2),(309,p 0xc98a48c520990628f2c518828c2)] ?_
  decide +kernel

theorem step91061 : Forces 13 101 10 [2,1,0,0,8,0,5,0,7,9,4,6] [] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step43950 : Forces 13 101 9 [2,1,0,0,8,0,5,0,7,0,4,6] [] Required := by
  refine splitGap ?_ step91056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91057⟩, step91058⟩, True.intro⟩, step91059⟩, True.intro⟩, step91060⟩, True.intro⟩, step91061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91062 : Forces 13 101 10 [2,1,0,0,0,8,5,0,7,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step91063 : Forces 13 101 10 [2,1,9,0,0,8,5,0,7,0,4,6] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step91064 : Forces 13 101 10 [2,1,0,9,0,8,5,0,7,0,4,6] [] Required := by
  refine priced 10002 [(196,p 0x19314932620e2d062649483c718838c2),(196,p 0x1931492a4a0e250622394824418820c2),(981,p 0x193149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step235384 : Forces 13 101 12 [2,1,0,0,9,8,5,0,7,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step235385 : Forces 13 101 12 [2,1,11,0,9,8,5,0,7,0,4,6] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step235386 : Forces 13 101 12 [2,1,0,11,9,8,5,0,7,0,4,6] [] Required := by
  refine priced 4999 [(77,p 0xc98a499310718830b4144a083c718838c2),(51,p 0xc98a4992d071483094144a083c718838c2),(513,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step235387 : Forces 13 101 12 [2,1,0,0,9,8,5,11,7,0,4,6] [] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step235388 : Forces 13 101 12 [2,1,0,0,9,8,5,0,7,11,4,6] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step154186 : Forces 13 101 11 [2,1,0,0,9,8,5,0,7,0,4,6] [] Required := by
  refine splitGap ?_ step235384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235385⟩, step235386⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235387⟩, True.intro⟩, step235388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91065 : Forces 13 101 10 [2,1,0,0,9,8,5,0,7,0,4,6] [] Required := by
  refine advance 10 12 ?_ step154186
  decide +kernel

theorem step91066 : Forces 13 101 10 [2,1,0,0,0,8,5,9,7,0,4,6] [] Required := by
  refine priced 10000 [(155,p 0x19314918a40c51c628c5d334618830c2),(310,p 0x64c524529044f24418820c2),(543,p 0x3262923cd24418820c2),(310,p 0x325a923cd24418820c2),(387,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step91067 : Forces 13 101 10 [2,1,0,0,0,8,5,0,7,9,4,6] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step43951 : Forces 13 101 9 [2,1,0,0,0,8,5,0,7,0,4,6] [] Required := by
  refine splitGap ?_ step91062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91063⟩, step91064⟩, step91065⟩, True.intro⟩, True.intro⟩, step91066⟩, True.intro⟩, step91067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43952 : Forces 13 101 9 [2,1,0,0,0,0,5,8,7,0,4,6] [] Required := by
  refine priced 10000 [(667,p 0x19314918a41344f2c518828c2),(666,p 0x192d4914a4133cb24418820c2)] ?_
  decide +kernel

theorem step43953 : Forces 13 101 9 [2,1,0,0,0,0,5,0,7,8,4,6] [] Required := by
  refine priced 18 [(1,p 0xc92839344f2c518828c2),(1,p 0x99283913cd24418820c2),(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step19630 : Forces 13 101 8 [2,1,0,0,0,0,5,0,7,0,4,6] [] Required := by
  refine splitGap ?_ step43947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43948⟩, step43949⟩, step43950⟩, step43951⟩, True.intro⟩, step43952⟩, True.intro⟩, step43953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43954 : Forces 13 101 9 [2,1,0,0,0,0,5,0,0,7,4,6] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step43955 : Forces 13 101 9 [2,1,8,0,0,0,5,0,0,7,4,6] [] Required := by
  refine collision 0 3 9 11 11 ?_
  decide +kernel

theorem step91068 : Forces 13 101 10 [2,1,0,8,0,0,5,0,0,7,4,6] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step91069 : Forces 13 101 10 [2,1,9,8,0,0,5,0,0,7,4,6] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step91070 : Forces 13 101 10 [2,1,0,8,9,0,5,0,0,7,4,6] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step91071 : Forces 13 101 10 [2,1,0,8,0,9,5,0,0,7,4,6] [] Required := by
  refine priced 10002 [(1667,p 0xca64a0e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step91072 : Forces 13 101 10 [2,1,0,8,0,0,5,9,0,7,4,6] [] Required := by
  refine priced 10003 [(635,p 0xc98940b49c9a239482c518828c2),(159,p 0xc96940a49c8a239482c518828c2),(952,p 0x25291e294a1c318818c2),(1111,p 0x1a294a)] ?_
  decide +kernel

theorem step91073 : Forces 13 101 10 [2,1,0,8,0,0,5,0,9,7,4,6] [] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step43956 : Forces 13 101 9 [2,1,0,8,0,0,5,0,0,7,4,6] [] Required := by
  refine splitGap ?_ step91068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91069⟩, True.intro⟩, step91070⟩, step91071⟩, True.intro⟩, step91072⟩, step91073⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43957 : Forces 13 101 9 [2,1,0,0,8,0,5,0,0,7,4,6] [] Required := by
  refine priced 10004 [(152,p 0x1964b41c990628f2c518828c2),(606,p 0x195ca41c890628f2c518828c2),(303,p 0x174c841c78e628b1c318818c2),(757,p 0x1544841c78c628b1c318818c2),(303,p 0x1084063182108)] ?_
  decide +kernel

theorem step43958 : Forces 13 101 9 [2,1,0,0,0,8,5,0,0,7,4,6] [] Required := by
  refine priced 9 [(1,p 0x1954941c420c3cd24418820c2),(1,p 0xaa2420e34b1c318818c2),(1,p 0x2108162108)] ?_
  decide +kernel

theorem step43959 : Forces 13 101 9 [2,1,0,0,0,0,5,8,0,7,4,6] [] Required := by
  refine priced 40 [(1,p 0x19312816939344f2c518828c2),(1,p 0x19312816939344f2c518820c2),(1,p 0x19312816939144f2c518820c2),(5,p 0x12948f2cb1c318818c2),(2,p 0x7962108)] ?_
  decide +kernel

theorem step43960 : Forces 13 101 9 [2,1,0,0,0,0,5,0,8,7,4,6] [] Required := by
  refine priced 18 [(1,p 0xc92839344f2c518828c2),(1,p 0x99283913cd24418820c2),(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step19631 : Forces 13 101 8 [2,1,0,0,0,0,5,0,0,7,4,6] [] Required := by
  refine splitGap ?_ step43954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43955⟩, step43956⟩, step43957⟩, step43958⟩, True.intro⟩, step43959⟩, step43960⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8947 : Forces 13 101 7 [2,1,0,0,0,0,5,0,0,0,4,6] [] Required := by
  refine splitGap ?_ step19624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19625⟩, step19626⟩, step19627⟩, step19628⟩, True.intro⟩, step19629⟩, step19630⟩, step19631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3391 : Forces 13 101 6 [2,1,0,0,0,0,5,0,0,0,4,0] [] Required := by
  refine splitGap ?_ step8939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8940⟩, step8941⟩, step8942⟩, step8943⟩, True.intro⟩, step8944⟩, step8945⟩, step8946⟩, True.intro⟩, step8947⟩
  decide +kernel

end Pure13L101
