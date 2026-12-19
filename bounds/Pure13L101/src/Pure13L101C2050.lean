import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20705 : Forces 13 101 8 [4,1,0,6,0,0,3,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c9a239482c518828c2),(1,p 0x196594c941c89e314824418820c2),(1,p 0x196534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step20706 : Forces 13 101 8 [4,1,7,6,0,0,3,0,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4d11ca40a51852882942),(1,p 0x196594c941c89e3148),(1,p 0x196534c841c79a2948)] ?_
  decide +kernel

theorem step20707 : Forces 13 101 8 [4,1,0,6,7,0,3,0,0,0,0,2] [] Required := by
  refine priced 9999 [(222,p 0xcb2cb2520e4c831441882c518828c2),(222,p 0xcb2cae520e44831439882c518828c2),(445,p 0xcb2caa4a0e44831439882c518828c2),(222,p 0xcb2caa4a0e44731439882c518828c2),(889,p 0x6554c8420318c),(222,p 0x2e5294)] ?_
  decide +kernel

theorem step20708 : Forces 13 101 8 [4,1,0,6,0,7,3,0,0,0,0,2] [] Required := by
  refine priced 10003 [(556,p 0xcb2caa4a0e25061e394824418820c2),(1111,p 0xcb2ba64a0e21061e394824418820c2),(555,p 0x5ca5284210)] ?_
  decide +kernel

theorem step20709 : Forces 13 101 8 [4,1,0,6,0,0,3,7,0,0,0,2] [] Required := by
  refine priced 10001 [(222,p 0xcb2c98940c49c9a241482c518828c2),(445,p 0xcb2c96940a49c9a241482c518828c2),(666,p 0xcb2a92940949c89e294824418820c2),(667,p 0x325294)] ?_
  decide +kernel

theorem step20710 : Forces 13 101 8 [4,1,0,6,0,0,3,0,7,0,0,2] [] Required := by
  refine priced 9999 [(370,p 0xcb262925ca41c9a239482c518828c2),(371,p 0xcb2629254a41c99e39482c518828c2),(185,p 0xcb2629254a41c99e394824418820c2),(370,p 0xcb262924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step47464 : Forces 13 101 9 [4,1,0,6,0,0,3,0,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step47465 : Forces 13 101 9 [4,1,8,6,0,0,3,0,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4d11ca40a51852882942),(1,p 0xc98b5194c941c89e3148),(1,p 0xc98b5134c841c79a2948)] ?_
  decide +kernel

theorem step47466 : Forces 13 101 9 [4,1,0,6,8,0,3,0,0,7,0,2] [] Required := by
  refine priced 10000 [(278,p 0x64c5a8cb2520e4c831441882c518828c2),(833,p 0x64c5a8caa520e44831439882c518828c2),(278,p 0x18b5894a4318c),(278,p 0xc5ac318c)] ?_
  decide +kernel

theorem step47467 : Forces 13 101 9 [4,1,0,6,0,8,3,0,0,7,0,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5a8caa4a0e21061e394824418820c2),(834,p 0x64c5a8ba64a0e21061e394824418820c2),(416,p 0x316b22420e)] ?_
  decide +kernel

theorem step97384 : Forces 13 101 10 [4,1,0,6,0,0,3,8,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step97385 : Forces 13 101 10 [4,1,9,6,0,0,3,8,0,7,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b51925281293913c52902946),(1,p 0xc98b51525281293913c52902946)] ?_
  decide +kernel

theorem step97386 : Forces 13 101 10 [4,1,0,6,9,0,3,8,0,7,0,2] [] Required := by
  refine priced 10001 [(556,p 0x3262d464c4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step97387 : Forces 13 101 10 [4,1,0,6,0,9,3,8,0,7,0,2] [] Required := by
  refine priced 9996 [(333,p 0x3262d464c4a0624e292626414834618830c2),(1000,p 0x19316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step97388 : Forces 13 101 10 [4,1,0,6,0,0,3,8,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step97389 : Forces 13 101 10 [4,1,0,6,0,0,3,8,0,7,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step47468 : Forces 13 101 9 [4,1,0,6,0,0,3,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step97384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97385⟩, True.intro⟩, step97386⟩, step97387⟩, True.intro⟩, True.intro⟩, step97388⟩, True.intro⟩, step97389⟩, True.intro⟩
  decide +kernel

theorem step47469 : Forces 13 101 9 [4,1,0,6,0,0,3,0,8,7,0,2] [] Required := by
  refine priced 9999 [(345,p 0x64c5a862d264a41c99e39482c518828c2),(345,p 0x64c5a862d254a41c89e39482c518820c2),(689,p 0x64c5a862d254941c89e394824418820c2)] ?_
  decide +kernel

theorem step97390 : Forces 13 101 10 [4,1,0,6,0,0,3,0,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step97391 : Forces 13 101 10 [4,1,9,6,0,0,3,0,0,7,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step97392 : Forces 13 101 10 [4,1,0,6,9,0,3,0,0,7,8,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step250026 : Forces 13 101 12 [4,1,0,6,0,9,3,0,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step250027 : Forces 13 101 12 [4,1,11,6,0,9,3,0,0,7,8,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step250028 : Forces 13 101 12 [4,1,0,6,11,9,3,0,0,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step402874 : Forces 13 101 14 [4,1,0,6,0,9,3,11,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step402875 : Forces 13 101 14 [4,1,13,6,0,9,3,11,0,7,8,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step449118 : Forces 13 101 17 [4,1,0,6,13,9,3,11,0,7,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449119 : Forces 13 101 17 [4,1,16,6,13,9,3,11,0,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step449120 : Forces 13 101 17 [4,1,0,6,13,9,3,11,16,7,8,2] [] Required := by
  refine collision 3 7 8 11 31 ?_
  decide +kernel

theorem step444256 : Forces 13 101 16 [4,1,0,6,13,9,3,11,0,7,8,2] [] Required := by
  refine splitGap ?_ step449118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449119⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449120⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431573 : Forces 13 101 15 [4,1,0,6,13,9,3,11,0,7,8,2] [] Required := by
  refine advance 9 11 ?_ step444256
  decide +kernel

theorem step402876 : Forces 13 101 14 [4,1,0,6,13,9,3,11,0,7,8,2] [] Required := by
  refine advance 6 8 ?_ step431573
  decide +kernel

theorem step402877 : Forces 13 101 14 [4,1,0,6,0,9,3,11,13,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step347022 : Forces 13 101 13 [4,1,0,6,0,9,3,11,0,7,8,2] [] Required := by
  refine splitGap ?_ step402874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402875⟩, True.intro⟩, step402876⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402877⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250029 : Forces 13 101 12 [4,1,0,6,0,9,3,11,0,7,8,2] [] Required := by
  refine advance 5 7 ?_ step347022
  decide +kernel

theorem step250030 : Forces 13 101 12 [4,1,0,6,0,9,3,0,11,7,8,2] [] Required := by
  refine priced 10002 [(333,p 0x2e520e250622394824418820c2),(1334,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step163281 : Forces 13 101 11 [4,1,0,6,0,9,3,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step250026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250027⟩, True.intro⟩, step250028⟩, True.intro⟩, True.intro⟩, step250029⟩, step250030⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97393 : Forces 13 101 10 [4,1,0,6,0,9,3,0,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step163281
  decide +kernel

theorem step250031 : Forces 13 101 12 [4,1,0,6,0,0,3,9,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step250032 : Forces 13 101 12 [4,1,11,6,0,0,3,9,0,7,8,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step250033 : Forces 13 101 12 [4,1,0,6,11,0,3,9,0,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step402878 : Forces 13 101 14 [4,1,0,6,0,11,3,9,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step402879 : Forces 13 101 14 [4,1,13,6,0,11,3,9,0,7,8,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step449121 : Forces 13 101 17 [4,1,0,6,13,11,3,9,0,7,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449122 : Forces 13 101 17 [4,1,16,6,13,11,3,9,0,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step449123 : Forces 13 101 17 [4,1,0,6,13,11,3,9,16,7,8,2] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step444257 : Forces 13 101 16 [4,1,0,6,13,11,3,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step449121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449123⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431574 : Forces 13 101 15 [4,1,0,6,13,11,3,9,0,7,8,2] [] Required := by
  refine advance 9 11 ?_ step444257
  decide +kernel

theorem step402880 : Forces 13 101 14 [4,1,0,6,13,11,3,9,0,7,8,2] [] Required := by
  refine advance 5 7 ?_ step431574
  decide +kernel

theorem step402881 : Forces 13 101 14 [4,1,0,6,0,11,3,9,13,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step347023 : Forces 13 101 13 [4,1,0,6,0,11,3,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step402878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402879⟩, True.intro⟩, step402880⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402881⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250034 : Forces 13 101 12 [4,1,0,6,0,11,3,9,0,7,8,2] [] Required := by
  refine advance 6 8 ?_ step347023
  decide +kernel

theorem step250035 : Forces 13 101 12 [4,1,0,6,0,0,3,9,11,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step163282 : Forces 13 101 11 [4,1,0,6,0,0,3,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step250031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250032⟩, True.intro⟩, step250033⟩, step250034⟩, True.intro⟩, True.intro⟩, step250035⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97394 : Forces 13 101 10 [4,1,0,6,0,0,3,9,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step163282
  decide +kernel

theorem step97395 : Forces 13 101 10 [4,1,0,6,0,0,3,0,9,7,8,2] [] Required := by
  refine priced 33 [(1,p 0x64c41c9a239482c518828c2),(4,p 0x4c941c89e314824418820c2),(3,p 0x294a)] ?_
  decide +kernel

theorem step47470 : Forces 13 101 9 [4,1,0,6,0,0,3,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step97390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97391⟩, True.intro⟩, step97392⟩, step97393⟩, True.intro⟩, step97394⟩, step97395⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20711 : Forces 13 101 8 [4,1,0,6,0,0,3,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step47464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47465⟩, True.intro⟩, step47466⟩, step47467⟩, True.intro⟩, step47468⟩, step47469⟩, True.intro⟩, step47470⟩, True.intro⟩
  decide +kernel

theorem step47471 : Forces 13 101 9 [4,1,0,6,0,0,3,0,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step47472 : Forces 13 101 9 [4,1,8,6,0,0,3,0,0,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step47473 : Forces 13 101 9 [4,1,0,6,8,0,3,0,0,0,7,2] [] Required := by
  refine priced 10003 [(220,p 0x32cb2620e4c831441882c518828c2),(110,p 0x32caa520e44831439882c518828c2),(769,p 0x32caa4a0e44831439882c518820c2),(110,p 0x32caa4a0e44731439882c518820c2),(110,p 0x2a4a52)] ?_
  decide +kernel

theorem step47474 : Forces 13 101 9 [4,1,0,6,0,8,3,0,0,0,7,2] [] Required := by
  refine priced 50 [(1,p 0x32caa520e25062239482c518820c2),(1,p 0x32caa520e250622394824418820c2),(4,p 0x32ca64a0e21061e394824418820c2),(2,p 0x32aa64a0e21061e314824418820c2),(2,p 0xa5284210)] ?_
  decide +kernel

theorem step163283 : Forces 13 101 11 [4,1,0,6,0,0,3,8,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step163284 : Forces 13 101 11 [4,1,10,6,0,0,3,8,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step163285 : Forces 13 101 11 [4,1,0,6,10,0,3,8,0,0,7,2] [] Required := by
  refine priced 10001 [(556,p 0x1964c4a0524e4c831441882c518828c2),(555,p 0x1964a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step347024 : Forces 13 101 13 [4,1,0,6,0,10,3,8,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step347025 : Forces 13 101 13 [4,1,12,6,0,10,3,8,0,0,7,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step347026 : Forces 13 101 13 [4,1,0,6,12,10,3,8,0,0,7,2] [] Required := by
  refine priced 10006 [(417,p 0xcb2625031271893094944a483c718838c2),(625,p 0x195494a04a4e24418820c2)] ?_
  decide +kernel

theorem step347027 : Forces 13 101 13 [4,1,0,6,0,10,3,8,12,0,7,2] [] Required := by
  refine priced 10004 [(189,p 0xc98a48c520628e31462649483c718830c2),(566,p 0x64c5245290294722394824418820c2),(660,p 0x1929491e294824418820c2)] ?_
  decide +kernel

theorem step347028 : Forces 13 101 13 [4,1,0,6,0,10,3,8,0,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step250036 : Forces 13 101 12 [4,1,0,6,0,10,3,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step347024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347025⟩, True.intro⟩, step347026⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347027⟩, step347028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163286 : Forces 13 101 11 [4,1,0,6,0,10,3,8,0,0,7,2] [] Required := by
  refine advance 6 8 ?_ step250036
  decide +kernel

theorem step163287 : Forces 13 101 11 [4,1,0,6,0,0,3,8,10,0,7,2] [] Required := by
  refine priced 33 [(2,p 0x19314918a40a51c9a239482c518828c2),(1,p 0x19314916a40a51c9a239482c518828c2),(1,p 0x64a52489a294824418820c2)] ?_
  decide +kernel

theorem step347029 : Forces 13 101 13 [4,1,0,6,0,0,3,8,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step347030 : Forces 13 101 13 [4,1,12,6,0,0,3,8,0,10,7,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step402882 : Forces 13 101 14 [4,1,0,6,12,0,3,8,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step402883 : Forces 13 101 14 [4,1,13,6,12,0,3,8,0,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step431575 : Forces 13 101 15 [4,1,0,6,12,13,3,8,0,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431576 : Forces 13 101 15 [4,1,14,6,12,13,3,8,0,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step431577 : Forces 13 101 15 [4,1,0,6,12,13,3,8,14,10,7,2] [] Required := by
  refine collision 3 6 8 11 31 ?_
  decide +kernel

theorem step402884 : Forces 13 101 14 [4,1,0,6,12,13,3,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step431575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431576⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431577⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402885 : Forces 13 101 14 [4,1,0,6,12,0,3,8,13,10,7,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step347031 : Forces 13 101 13 [4,1,0,6,12,0,3,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step402882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402883⟩, True.intro⟩, True.intro⟩, step402884⟩, True.intro⟩, True.intro⟩, step402885⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402886 : Forces 13 101 14 [4,1,0,6,0,12,3,8,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step402887 : Forces 13 101 14 [4,1,13,6,0,12,3,8,0,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step402888 : Forces 13 101 14 [4,1,0,6,13,12,3,8,0,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step402889 : Forces 13 101 14 [4,1,0,6,0,12,3,8,13,10,7,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step347032 : Forces 13 101 13 [4,1,0,6,0,12,3,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step402886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402887⟩, True.intro⟩, step402888⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402889⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347033 : Forces 13 101 13 [4,1,0,6,0,0,3,8,12,10,7,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step250037 : Forces 13 101 12 [4,1,0,6,0,0,3,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step347029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347030⟩, True.intro⟩, step347031⟩, step347032⟩, True.intro⟩, True.intro⟩, step347033⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163288 : Forces 13 101 11 [4,1,0,6,0,0,3,8,0,10,7,2] [] Required := by
  refine advance 6 8 ?_ step250037
  decide +kernel

theorem step97396 : Forces 13 101 10 [4,1,0,6,0,0,3,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step163283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163284⟩, True.intro⟩, step163285⟩, step163286⟩, True.intro⟩, True.intro⟩, step163287⟩, step163288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47475 : Forces 13 101 9 [4,1,0,6,0,0,3,8,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step97396
  decide +kernel

theorem step47476 : Forces 13 101 9 [4,1,0,6,0,0,3,0,8,0,7,2] [] Required := by
  refine priced 8 [(1,p 0x32629254a41c99e39482c518820c2)] ?_
  decide +kernel

theorem step163289 : Forces 13 101 11 [4,1,0,6,0,0,3,0,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step163290 : Forces 13 101 11 [4,1,10,6,0,0,3,0,0,8,7,2] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step250038 : Forces 13 101 12 [4,1,0,6,10,0,3,0,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step250039 : Forces 13 101 12 [4,1,11,6,10,0,3,0,0,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step347034 : Forces 13 101 13 [4,1,0,6,10,11,3,0,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step347035 : Forces 13 101 13 [4,1,12,6,10,11,3,0,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step347036 : Forces 13 101 13 [4,1,0,6,10,11,3,12,0,8,7,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step347037 : Forces 13 101 13 [4,1,0,6,10,11,3,0,12,8,7,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step250040 : Forces 13 101 12 [4,1,0,6,10,11,3,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step347034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347035⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347036⟩, step347037⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347038 : Forces 13 101 13 [4,1,0,6,10,0,3,11,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step347039 : Forces 13 101 13 [4,1,12,6,10,0,3,11,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step347040 : Forces 13 101 13 [4,1,0,6,10,12,3,11,0,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step347041 : Forces 13 101 13 [4,1,0,6,10,0,3,11,12,8,7,2] [] Required := by
  refine priced 28 [(1,p 0x4c831441882c518828c2),(2,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step250041 : Forces 13 101 12 [4,1,0,6,10,0,3,11,0,8,7,2] [] Required := by
  refine splitGap ?_ step347038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347039⟩, True.intro⟩, True.intro⟩, step347040⟩, True.intro⟩, True.intro⟩, step347041⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250042 : Forces 13 101 12 [4,1,0,6,10,0,3,0,11,8,7,2] [] Required := by
  refine priced 10003 [(196,p 0x325a0e4c831439882c518828c2),(588,p 0x2a520e44731439882c518820c2),(589,p 0x2a4a0e447314398824418820c2)] ?_
  decide +kernel

theorem step163291 : Forces 13 101 11 [4,1,0,6,10,0,3,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step250038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250039⟩, True.intro⟩, True.intro⟩, step250040⟩, True.intro⟩, step250041⟩, step250042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250043 : Forces 13 101 12 [4,1,0,6,0,10,3,0,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step250044 : Forces 13 101 12 [4,1,11,6,0,10,3,0,0,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step250045 : Forces 13 101 12 [4,1,0,6,11,10,3,0,0,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step347042 : Forces 13 101 13 [4,1,0,6,0,10,3,11,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step347043 : Forces 13 101 13 [4,1,12,6,0,10,3,11,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step449124 : Forces 13 101 17 [4,1,0,6,12,10,3,11,0,8,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449125 : Forces 13 101 17 [4,1,16,6,12,10,3,11,0,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step449126 : Forces 13 101 17 [4,1,0,6,12,10,3,11,16,8,7,2] [] Required := by
  refine collision 3 7 8 11 31 ?_
  decide +kernel

theorem step444258 : Forces 13 101 16 [4,1,0,6,12,10,3,11,0,8,7,2] [] Required := by
  refine splitGap ?_ step449124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449125⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449126⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431578 : Forces 13 101 15 [4,1,0,6,12,10,3,11,0,8,7,2] [] Required := by
  refine advance 9 11 ?_ step444258
  decide +kernel

theorem step402890 : Forces 13 101 14 [4,1,0,6,12,10,3,11,0,8,7,2] [] Required := by
  refine advance 6 8 ?_ step431578
  decide +kernel

theorem step347044 : Forces 13 101 13 [4,1,0,6,12,10,3,11,0,8,7,2] [] Required := by
  refine advance 5 7 ?_ step402890
  decide +kernel

theorem step347045 : Forces 13 101 13 [4,1,0,6,0,10,3,11,12,8,7,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step250046 : Forces 13 101 12 [4,1,0,6,0,10,3,11,0,8,7,2] [] Required := by
  refine splitGap ?_ step347042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347043⟩, True.intro⟩, step347044⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347045⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250047 : Forces 13 101 12 [4,1,0,6,0,10,3,0,11,8,7,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step163292 : Forces 13 101 11 [4,1,0,6,0,10,3,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step250043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250044⟩, True.intro⟩, step250045⟩, True.intro⟩, True.intro⟩, step250046⟩, step250047⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250048 : Forces 13 101 12 [4,1,0,6,0,0,3,10,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step250049 : Forces 13 101 12 [4,1,11,6,0,0,3,10,0,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step250050 : Forces 13 101 12 [4,1,0,6,11,0,3,10,0,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step347046 : Forces 13 101 13 [4,1,0,6,0,11,3,10,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step347047 : Forces 13 101 13 [4,1,12,6,0,11,3,10,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step449127 : Forces 13 101 17 [4,1,0,6,12,11,3,10,0,8,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449128 : Forces 13 101 17 [4,1,16,6,12,11,3,10,0,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step449129 : Forces 13 101 17 [4,1,0,6,12,11,3,10,16,8,7,2] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step444259 : Forces 13 101 16 [4,1,0,6,12,11,3,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step449127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449128⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431579 : Forces 13 101 15 [4,1,0,6,12,11,3,10,0,8,7,2] [] Required := by
  refine advance 9 11 ?_ step444259
  decide +kernel

theorem step402891 : Forces 13 101 14 [4,1,0,6,12,11,3,10,0,8,7,2] [] Required := by
  refine advance 5 7 ?_ step431579
  decide +kernel

theorem step347048 : Forces 13 101 13 [4,1,0,6,12,11,3,10,0,8,7,2] [] Required := by
  refine advance 6 8 ?_ step402891
  decide +kernel

theorem step347049 : Forces 13 101 13 [4,1,0,6,0,11,3,10,12,8,7,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step250051 : Forces 13 101 12 [4,1,0,6,0,11,3,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step347046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347047⟩, True.intro⟩, step347048⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347049⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250052 : Forces 13 101 12 [4,1,0,6,0,0,3,10,11,8,7,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step163293 : Forces 13 101 11 [4,1,0,6,0,0,3,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step250048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250049⟩, True.intro⟩, step250050⟩, step250051⟩, True.intro⟩, True.intro⟩, step250052⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163294 : Forces 13 101 11 [4,1,0,6,0,0,3,0,10,8,7,2] [] Required := by
  refine priced 10003 [(476,p 0x64a41c89e39482c518820c2),(238,p 0x54941c89e39482c518820c2),(715,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step97397 : Forces 13 101 10 [4,1,0,6,0,0,3,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step163289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163290⟩, True.intro⟩, step163291⟩, step163292⟩, True.intro⟩, step163293⟩, step163294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47477 : Forces 13 101 9 [4,1,0,6,0,0,3,0,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step97397
  decide +kernel

theorem step20712 : Forces 13 101 8 [4,1,0,6,0,0,3,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step47471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47472⟩, True.intro⟩, step47473⟩, step47474⟩, True.intro⟩, step47475⟩, step47476⟩, step47477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9250 : Forces 13 101 7 [4,1,0,6,0,0,3,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step20705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20706⟩, True.intro⟩, step20707⟩, step20708⟩, True.intro⟩, step20709⟩, step20710⟩, step20711⟩, step20712⟩, True.intro⟩
  decide +kernel

end Pure13L101
