import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4250 : Forces 13 101 7 [1,2,0,6,0,0,5,0,0,0,4,0] [] Required := by
  refine priced 10003 [(278,p 0x3263166595cb41c9a241482c518828c2),(278,p 0x3263166595ca41c8a239482c518828c2),(277,p 0x3263166594c941c89e314824418820c2),(556,p 0x3263166574c941c89e314824418820c2)] ?_
  decide +kernel

theorem step4251 : Forces 13 101 7 [1,2,0,0,6,0,5,0,0,0,4,0] [] Required := by
  refine priced 33 [(2,p 0x3263166595ca41c990628f2c518828c2),(1,p 0x32631665954941c890628d2c518828c2),(2,p 0x3263166554c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step4252 : Forces 13 101 7 [1,2,0,0,0,6,5,0,0,0,4,0] [] Required := by
  refine priced 9999 [(286,p 0x32631665964c41c5a0c4d13c718838c2),(17,p 0x3263166595ca41c4a0c44f24418820c2),(758,p 0x3263166594c941c420c3cd24418820c2),(117,p 0x3263166574c841c420c3cb1c318818c2),(236,p 0x32631665344841c420c3491c318818c2)] ?_
  decide +kernel

theorem step4253 : Forces 13 101 7 [1,2,0,0,0,0,5,6,0,0,4,0] [] Required := by
  refine priced 10004 [(556,p 0x32631665931281693934512c518828c2),(277,p 0x32631665725281293913cb24418820c2),(278,p 0x32631665325281293913cb24418820c2),(556,p 0x19318b32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step4254 : Forces 13 101 7 [1,2,0,0,0,0,5,0,6,0,4,0] [] Required := by
  refine priced 10001 [(286,p 0x32631664c524b9483934cf34518828c2),(285,p 0x32631664c524b94839344f2c518828c2),(286,p 0x32631664c52499283913cd24418820c2),(286,p 0x32631664c52499283913cb24418820c2),(286,p 0x32631664b524992838f3cb24318818c2)] ?_
  decide +kernel

theorem step4255 : Forces 13 101 7 [1,2,0,0,0,0,5,0,0,6,4,0] [] Required := by
  refine priced 10000 [(370,p 0x326316318a32b96839344f2c518828c2),(124,p 0x326316318a32b94839144f2c518828c2),(370,p 0x326316318a32a9283913cd24418820c2),(247,p 0x326316318a2e99083913cb24418820c2),(617,p 0x326316318a2a890838f34b1c318818c2),(371,p 0xc98c5884206962108)] ?_
  decide +kernel

theorem step10573 : Forces 13 101 8 [1,2,0,0,0,0,5,0,0,0,4,6] [7] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f2c518828c2),(1,p 0xcb299283913cd24418820c2),(1,p 0xca6990838f34b1c318818c2)] ?_
  decide +kernel

theorem step10574 : Forces 13 101 8 [1,2,7,0,0,0,5,0,0,0,4,6] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

theorem step22662 : Forces 13 101 9 [1,2,0,7,0,0,5,0,0,0,4,6] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step22663 : Forces 13 101 9 [1,2,8,7,0,0,5,0,0,0,4,6] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step22664 : Forces 13 101 9 [1,2,0,7,8,0,5,0,0,0,4,6] [] Required := by
  refine priced 10000 [(741,p 0x32cae520e4c831439882c518828c2),(370,p 0x32caa4a0e44831439882c518828c2),(370,p 0xa528318c)] ?_
  decide +kernel

theorem step50969 : Forces 13 101 10 [1,2,0,7,0,8,5,0,0,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step50970 : Forces 13 101 10 [1,2,9,7,0,8,5,0,0,0,4,6] [] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step50971 : Forces 13 101 10 [1,2,0,7,9,8,5,0,0,0,4,6] [] Required := by
  refine priced 84 [(1,p 0x19659310716830a4144a083c718838c2),(3,p 0x196592d0714830941442083c718838c2),(4,p 0x6594c941c420c24418820c2)] ?_
  decide +kernel

theorem step166303 : Forces 13 101 12 [1,2,0,7,0,8,5,9,0,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step166304 : Forces 13 101 12 [1,2,11,7,0,8,5,9,0,0,4,6] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step166305 : Forces 13 101 12 [1,2,0,7,11,8,5,9,0,0,4,6] [] Required := by
  refine priced 10000 [(667,p 0x32c96940a49c4a4c2c518828c2),(666,p 0x195c94a04a4e24418820c2)] ?_
  decide +kernel

theorem step166306 : Forces 13 101 12 [1,2,0,7,0,8,5,9,11,0,4,6] [] Required := by
  refine priced 99 [(1,p 0xc98a48c520628e2d462649483c718838c2),(5,p 0x3262922d4822394824418820c2),(9,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step253474 : Forces 13 101 13 [1,2,0,7,0,8,5,9,0,11,4,6] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step253475 : Forces 13 101 13 [1,2,12,7,0,8,5,9,0,11,4,6] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step253476 : Forces 13 101 13 [1,2,0,7,12,8,5,9,0,11,4,6] [] Required := by
  refine priced 10002 [(1667,p 0x5c94a04a4e24418820c2),(1666,p 0x4a52)] ?_
  decide +kernel

theorem step253477 : Forces 13 101 13 [1,2,0,7,0,8,5,9,12,11,4,6] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step166307 : Forces 13 101 12 [1,2,0,7,0,8,5,9,0,11,4,6] [] Required := by
  refine splitGap ?_ step253474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253475⟩, True.intro⟩, step253476⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253477⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101351 : Forces 13 101 11 [1,2,0,7,0,8,5,9,0,0,4,6] [] Required := by
  refine splitGap ?_ step166303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166304⟩, True.intro⟩, step166305⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166306⟩, step166307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50972 : Forces 13 101 10 [1,2,0,7,0,8,5,9,0,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101351
  decide +kernel

theorem step50973 : Forces 13 101 10 [1,2,0,7,0,8,5,0,9,0,4,6] [] Required := by
  refine priced 10003 [(476,p 0x1931492a4a0e25061e39482c518828c2),(953,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step50974 : Forces 13 101 10 [1,2,0,7,0,8,5,0,0,9,4,6] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step22665 : Forces 13 101 9 [1,2,0,7,0,8,5,0,0,0,4,6] [] Required := by
  refine splitGap ?_ step50969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50970⟩, True.intro⟩, step50971⟩, True.intro⟩, True.intro⟩, step50972⟩, step50973⟩, step50974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50975 : Forces 13 101 10 [1,2,0,7,0,0,5,8,0,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step50976 : Forces 13 101 10 [1,2,9,7,0,0,5,8,0,0,4,6] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step50977 : Forces 13 101 10 [1,2,0,7,9,0,5,8,0,0,4,6] [] Required := by
  refine priced 9 [(1,p 0x1964b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step166308 : Forces 13 101 12 [1,2,0,7,0,9,5,8,0,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step166309 : Forces 13 101 12 [1,2,11,7,0,9,5,8,0,0,4,6] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step166310 : Forces 13 101 12 [1,2,0,7,11,9,5,8,0,0,4,6] [] Required := by
  refine priced 10000 [(667,p 0x32c96940a49c4a4c2c518828c2),(666,p 0x195c94a04a4e24418820c2)] ?_
  decide +kernel

theorem step166311 : Forces 13 101 12 [1,2,0,7,0,9,5,8,11,0,4,6] [] Required := by
  refine priced 99 [(1,p 0xc98a48c520628e2d462649483c718838c2),(5,p 0x3262922d4822394824418820c2),(9,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step253478 : Forces 13 101 13 [1,2,0,7,0,9,5,8,0,11,4,6] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step253479 : Forces 13 101 13 [1,2,12,7,0,9,5,8,0,11,4,6] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step253480 : Forces 13 101 13 [1,2,0,7,12,9,5,8,0,11,4,6] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step253481 : Forces 13 101 13 [1,2,0,7,0,9,5,8,12,11,4,6] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step166312 : Forces 13 101 12 [1,2,0,7,0,9,5,8,0,11,4,6] [] Required := by
  refine splitGap ?_ step253478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253479⟩, True.intro⟩, step253480⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253481⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101352 : Forces 13 101 11 [1,2,0,7,0,9,5,8,0,0,4,6] [] Required := by
  refine splitGap ?_ step166308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166309⟩, True.intro⟩, step166310⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166311⟩, step166312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50978 : Forces 13 101 10 [1,2,0,7,0,9,5,8,0,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101352
  decide +kernel

theorem step50979 : Forces 13 101 10 [1,2,0,7,0,0,5,8,9,0,4,6] [] Required := by
  refine priced 10002 [(529,p 0x19314918a40b51c9a239482c518828c2),(265,p 0x19314914a40a51c9a239482c518828c2),(158,p 0x64b52499e314824418820c2),(159,p 0x64a52499e314824418820c2),(159,p 0x64a52489a294824418820c2)] ?_
  decide +kernel

theorem step50980 : Forces 13 101 10 [1,2,0,7,0,0,5,8,0,9,4,6] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step22666 : Forces 13 101 9 [1,2,0,7,0,0,5,8,0,0,4,6] [] Required := by
  refine splitGap ?_ step50975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50976⟩, True.intro⟩, step50977⟩, step50978⟩, True.intro⟩, True.intro⟩, step50979⟩, step50980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22667 : Forces 13 101 9 [1,2,0,7,0,0,5,0,8,0,4,6] [] Required := by
  refine priced 10000 [(667,p 0x3262925ca41c9a239482c518828c2),(666,p 0x3262924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step50981 : Forces 13 101 10 [1,2,0,7,0,0,5,0,0,8,4,6] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step50982 : Forces 13 101 10 [1,2,9,7,0,0,5,0,0,8,4,6] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step166313 : Forces 13 101 12 [1,2,0,7,9,0,5,0,0,8,4,6] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step166314 : Forces 13 101 12 [1,2,11,7,9,0,5,0,0,8,4,6] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step166315 : Forces 13 101 12 [1,2,0,7,9,11,5,0,0,8,4,6] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step166316 : Forces 13 101 12 [1,2,0,7,9,0,5,11,0,8,4,6] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step166317 : Forces 13 101 12 [1,2,0,7,9,0,5,0,11,8,4,6] [] Required := by
  refine priced 9999 [(667,p 0x2e520e44731439882c518828c2),(666,p 0x2a4a0e447314398824418820c2),(667,p 0x8420318c)] ?_
  decide +kernel

theorem step101353 : Forces 13 101 11 [1,2,0,7,9,0,5,0,0,8,4,6] [] Required := by
  refine splitGap ?_ step166313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166314⟩, True.intro⟩, True.intro⟩, step166315⟩, True.intro⟩, step166316⟩, step166317⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50983 : Forces 13 101 10 [1,2,0,7,9,0,5,0,0,8,4,6] [] Required := by
  refine advance 10 12 ?_ step101353
  decide +kernel

theorem step166318 : Forces 13 101 12 [1,2,0,7,0,9,5,0,0,8,4,6] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step166319 : Forces 13 101 12 [1,2,11,7,0,9,5,0,0,8,4,6] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step166320 : Forces 13 101 12 [1,2,0,7,11,9,5,0,0,8,4,6] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step349380 : Forces 13 101 14 [1,2,0,7,0,9,5,11,0,8,4,6] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step349381 : Forces 13 101 14 [1,2,13,7,0,9,5,11,0,8,4,6] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step432262 : Forces 13 101 16 [1,2,0,7,13,9,5,11,0,8,4,6] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432263 : Forces 13 101 16 [1,2,15,7,13,9,5,11,0,8,4,6] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step432264 : Forces 13 101 16 [1,2,0,7,13,9,5,11,15,8,4,6] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step404126 : Forces 13 101 15 [1,2,0,7,13,9,5,11,0,8,4,6] [] Required := by
  refine splitGap ?_ step432262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432263⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432264⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349382 : Forces 13 101 14 [1,2,0,7,13,9,5,11,0,8,4,6] [] Required := by
  refine advance 5 7 ?_ step404126
  decide +kernel

theorem step349383 : Forces 13 101 14 [1,2,0,7,0,9,5,11,13,8,4,6] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step253482 : Forces 13 101 13 [1,2,0,7,0,9,5,11,0,8,4,6] [] Required := by
  refine splitGap ?_ step349380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349381⟩, True.intro⟩, step349382⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349383⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166321 : Forces 13 101 12 [1,2,0,7,0,9,5,11,0,8,4,6] [] Required := by
  refine advance 9 11 ?_ step253482
  decide +kernel

theorem step166322 : Forces 13 101 12 [1,2,0,7,0,9,5,0,11,8,4,6] [] Required := by
  refine priced 10002 [(1667,p 0x264a0e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step101354 : Forces 13 101 11 [1,2,0,7,0,9,5,0,0,8,4,6] [] Required := by
  refine splitGap ?_ step166318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166319⟩, True.intro⟩, step166320⟩, True.intro⟩, True.intro⟩, step166321⟩, step166322⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50984 : Forces 13 101 10 [1,2,0,7,0,9,5,0,0,8,4,6] [] Required := by
  refine advance 10 12 ?_ step101354
  decide +kernel

theorem step166323 : Forces 13 101 12 [1,2,0,7,0,0,5,9,0,8,4,6] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step166324 : Forces 13 101 12 [1,2,11,7,0,0,5,9,0,8,4,6] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step166325 : Forces 13 101 12 [1,2,0,7,11,0,5,9,0,8,4,6] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step349384 : Forces 13 101 14 [1,2,0,7,0,11,5,9,0,8,4,6] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step349385 : Forces 13 101 14 [1,2,13,7,0,11,5,9,0,8,4,6] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step432265 : Forces 13 101 16 [1,2,0,7,13,11,5,9,0,8,4,6] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432266 : Forces 13 101 16 [1,2,15,7,13,11,5,9,0,8,4,6] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step432267 : Forces 13 101 16 [1,2,0,7,13,11,5,9,15,8,4,6] [] Required := by
  refine collision 3 7 7 11 36 ?_
  decide +kernel

theorem step404127 : Forces 13 101 15 [1,2,0,7,13,11,5,9,0,8,4,6] [] Required := by
  refine splitGap ?_ step432265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432267⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349386 : Forces 13 101 14 [1,2,0,7,13,11,5,9,0,8,4,6] [] Required := by
  refine advance 6 8 ?_ step404127
  decide +kernel

theorem step349387 : Forces 13 101 14 [1,2,0,7,0,11,5,9,13,8,4,6] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step253483 : Forces 13 101 13 [1,2,0,7,0,11,5,9,0,8,4,6] [] Required := by
  refine splitGap ?_ step349384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349385⟩, True.intro⟩, step349386⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349387⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166326 : Forces 13 101 12 [1,2,0,7,0,11,5,9,0,8,4,6] [] Required := by
  refine advance 9 11 ?_ step253483
  decide +kernel

theorem step166327 : Forces 13 101 12 [1,2,0,7,0,0,5,9,11,8,4,6] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step101355 : Forces 13 101 11 [1,2,0,7,0,0,5,9,0,8,4,6] [] Required := by
  refine splitGap ?_ step166323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166324⟩, True.intro⟩, step166325⟩, step166326⟩, True.intro⟩, True.intro⟩, step166327⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50985 : Forces 13 101 10 [1,2,0,7,0,0,5,9,0,8,4,6] [] Required := by
  refine advance 10 12 ?_ step101355
  decide +kernel

theorem step50986 : Forces 13 101 10 [1,2,0,7,0,0,5,0,9,8,4,6] [] Required := by
  refine priced 10003 [(714,p 0x5ca41c89e39482c518820c2),(715,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step22668 : Forces 13 101 9 [1,2,0,7,0,0,5,0,0,8,4,6] [] Required := by
  refine splitGap ?_ step50981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50982⟩, True.intro⟩, step50983⟩, step50984⟩, True.intro⟩, step50985⟩, step50986⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10575 : Forces 13 101 8 [1,2,0,7,0,0,5,0,0,0,4,6] [] Required := by
  refine splitGap ?_ step22662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22663⟩, True.intro⟩, step22664⟩, step22665⟩, True.intro⟩, step22666⟩, step22667⟩, step22668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22669 : Forces 13 101 9 [1,2,0,0,7,0,5,0,0,0,4,6] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step22670 : Forces 13 101 9 [1,2,8,0,7,0,5,0,0,0,4,6] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step22671 : Forces 13 101 9 [1,2,0,8,7,0,5,0,0,0,4,6] [] Required := by
  refine priced 10000 [(741,p 0x32cae520e4c831439882c518828c2),(370,p 0x32caa4a0e44831439882c518828c2),(370,p 0xa528318c)] ?_
  decide +kernel

theorem step50987 : Forces 13 101 10 [1,2,0,0,7,8,5,0,0,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step50988 : Forces 13 101 10 [1,2,9,0,7,8,5,0,0,0,4,6] [] Required := by
  refine priced 9 [(1,p 0xcb2992838841868841842082102),(1,p 0x6534c841c2908),(1,p 0x4c84202108)] ?_
  decide +kernel

theorem step50989 : Forces 13 101 10 [1,2,0,9,7,8,5,0,0,0,4,6] [] Required := by
  refine priced 84 [(1,p 0x19659310716830a4144a083c718838c2),(3,p 0x196592d0714830941442083c718838c2),(4,p 0x6594c941c420c24418820c2)] ?_
  decide +kernel

theorem step50990 : Forces 13 101 10 [1,2,0,0,7,8,5,9,0,0,4,6] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step166328 : Forces 13 101 12 [1,2,0,0,7,8,5,0,9,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step166329 : Forces 13 101 12 [1,2,11,0,7,8,5,0,9,0,4,6] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step166330 : Forces 13 101 12 [1,2,0,11,7,8,5,0,9,0,4,6] [] Required := by
  refine priced 10002 [(196,p 0xc98a49931071683094144a083c718838c2),(196,p 0x64c524a928389418420a24418820c2),(981,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step166331 : Forces 13 101 12 [1,2,0,0,7,8,5,11,9,0,4,6] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step166332 : Forces 13 101 12 [1,2,0,0,7,8,5,0,9,11,4,6] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step101356 : Forces 13 101 11 [1,2,0,0,7,8,5,0,9,0,4,6] [] Required := by
  refine splitGap ?_ step166328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166329⟩, step166330⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166331⟩, True.intro⟩, step166332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50991 : Forces 13 101 10 [1,2,0,0,7,8,5,0,9,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101356
  decide +kernel

theorem step50992 : Forces 13 101 10 [1,2,0,0,7,8,5,0,0,9,4,6] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step22672 : Forces 13 101 9 [1,2,0,0,7,8,5,0,0,0,4,6] [] Required := by
  refine splitGap ?_ step50987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50988⟩, step50989⟩, True.intro⟩, True.intro⟩, True.intro⟩, step50990⟩, step50991⟩, step50992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50993 : Forces 13 101 10 [1,2,0,0,7,0,5,8,0,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step50994 : Forces 13 101 10 [1,2,9,0,7,0,5,8,0,0,4,6] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step50995 : Forces 13 101 10 [1,2,0,9,7,0,5,8,0,0,4,6] [] Required := by
  refine priced 9 [(1,p 0x1964b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step50996 : Forces 13 101 10 [1,2,0,0,7,9,5,8,0,0,4,6] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step50997 : Forces 13 101 10 [1,2,0,0,7,0,5,8,9,0,4,6] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step50998 : Forces 13 101 10 [1,2,0,0,7,0,5,8,0,9,4,6] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step22673 : Forces 13 101 9 [1,2,0,0,7,0,5,8,0,0,4,6] [] Required := by
  refine splitGap ?_ step50993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50994⟩, step50995⟩, True.intro⟩, step50996⟩, True.intro⟩, True.intro⟩, step50997⟩, step50998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50999 : Forces 13 101 10 [1,2,0,0,7,0,5,0,8,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step51000 : Forces 13 101 10 [1,2,9,0,7,0,5,0,8,0,4,6] [] Required := by
  refine priced 5 [(1,p 0x192d49264a0e3c731458841842082102),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step51001 : Forces 13 101 10 [1,2,0,9,7,0,5,0,8,0,4,6] [] Required := by
  refine priced 9999 [(833,p 0x1931492e520e4c831439882c518828c2),(278,p 0x1931492a4a0e44731439882c518828c2),(556,p 0xa528318c)] ?_
  decide +kernel

theorem step166333 : Forces 13 101 12 [1,2,0,0,7,9,5,0,8,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step166334 : Forces 13 101 12 [1,2,11,0,7,9,5,0,8,0,4,6] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step253484 : Forces 13 101 13 [1,2,0,11,7,9,5,0,8,0,4,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step253485 : Forces 13 101 13 [1,2,12,11,7,9,5,0,8,0,4,6] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step253486 : Forces 13 101 13 [1,2,0,11,7,9,5,12,8,0,4,6] [] Required := by
  refine priced 10004 [(50,p 0x326292314818a38c518528a44718838c2),(148,p 0x19314918a40c51c628c44718838c2),(50,p 0x19314918a40c51c628c34618830c2),(1039,p 0x32629224418820c2)] ?_
  decide +kernel

theorem step253487 : Forces 13 101 13 [1,2,0,11,7,9,5,0,8,12,4,6] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step166335 : Forces 13 101 12 [1,2,0,11,7,9,5,0,8,0,4,6] [] Required := by
  refine splitGap ?_ step253484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253485⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253486⟩, True.intro⟩, step253487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166336 : Forces 13 101 12 [1,2,0,0,7,9,5,11,8,0,4,6] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step166337 : Forces 13 101 12 [1,2,0,0,7,9,5,0,8,11,4,6] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step101357 : Forces 13 101 11 [1,2,0,0,7,9,5,0,8,0,4,6] [] Required := by
  refine splitGap ?_ step166333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166334⟩, step166335⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166336⟩, True.intro⟩, step166337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51002 : Forces 13 101 10 [1,2,0,0,7,9,5,0,8,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101357
  decide +kernel

theorem step51003 : Forces 13 101 10 [1,2,0,0,7,0,5,9,8,0,4,6] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step51004 : Forces 13 101 10 [1,2,0,0,7,0,5,0,8,9,4,6] [] Required := by
  refine priced 10002 [(111,p 0x64b41c990628f2c518828c2),(556,p 0x5ca41c88e628f2c518828c2),(222,p 0x54a41c88e628f24418820c2),(889,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step22674 : Forces 13 101 9 [1,2,0,0,7,0,5,0,8,0,4,6] [] Required := by
  refine splitGap ?_ step50999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51000⟩, step51001⟩, True.intro⟩, step51002⟩, True.intro⟩, step51003⟩, True.intro⟩, step51004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51005 : Forces 13 101 10 [1,2,0,0,7,0,5,0,0,8,4,6] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step51006 : Forces 13 101 10 [1,2,9,0,7,0,5,0,0,8,4,6] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step166338 : Forces 13 101 12 [1,2,0,9,7,0,5,0,0,8,4,6] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step166339 : Forces 13 101 12 [1,2,11,9,7,0,5,0,0,8,4,6] [] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c83143988),(1,p 0xca64a0e4473143188),(1,p 0x4d321071e318a)] ?_
  decide +kernel

theorem step166340 : Forces 13 101 12 [1,2,0,9,7,11,5,0,0,8,4,6] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step166341 : Forces 13 101 12 [1,2,0,9,7,0,5,11,0,8,4,6] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step166342 : Forces 13 101 12 [1,2,0,9,7,0,5,0,11,8,4,6] [] Required := by
  refine priced 9 [(1,p 0x2e520e44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step101358 : Forces 13 101 11 [1,2,0,9,7,0,5,0,0,8,4,6] [] Required := by
  refine splitGap ?_ step166338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166339⟩, True.intro⟩, True.intro⟩, step166340⟩, True.intro⟩, step166341⟩, step166342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51007 : Forces 13 101 10 [1,2,0,9,7,0,5,0,0,8,4,6] [] Required := by
  refine advance 10 12 ?_ step101358
  decide +kernel

theorem step51008 : Forces 13 101 10 [1,2,0,0,7,9,5,0,0,8,4,6] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(1667,p 0x1544841c2908)] ?_
  decide +kernel

theorem step166343 : Forces 13 101 12 [1,2,0,0,7,0,5,9,0,8,4,6] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step166344 : Forces 13 101 12 [1,2,11,0,7,0,5,9,0,8,4,6] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step166345 : Forces 13 101 12 [1,2,0,11,7,0,5,9,0,8,4,6] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step166346 : Forces 13 101 12 [1,2,0,0,7,11,5,9,0,8,4,6] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step166347 : Forces 13 101 12 [1,2,0,0,7,0,5,9,11,8,4,6] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step101359 : Forces 13 101 11 [1,2,0,0,7,0,5,9,0,8,4,6] [] Required := by
  refine splitGap ?_ step166343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166344⟩, step166345⟩, True.intro⟩, step166346⟩, True.intro⟩, True.intro⟩, step166347⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51009 : Forces 13 101 10 [1,2,0,0,7,0,5,9,0,8,4,6] [] Required := by
  refine advance 10 12 ?_ step101359
  decide +kernel

theorem step51010 : Forces 13 101 10 [1,2,0,0,7,0,5,0,9,8,4,6] [] Required := by
  refine priced 10002 [(111,p 0x64b41c990628f2c518828c2),(556,p 0x5ca41c88e628f2c518828c2),(222,p 0x54a41c88e628f24418820c2),(889,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step22675 : Forces 13 101 9 [1,2,0,0,7,0,5,0,0,8,4,6] [] Required := by
  refine splitGap ?_ step51005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51006⟩, step51007⟩, True.intro⟩, step51008⟩, True.intro⟩, step51009⟩, step51010⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10576 : Forces 13 101 8 [1,2,0,0,7,0,5,0,0,0,4,6] [] Required := by
  refine splitGap ?_ step22669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22670⟩, step22671⟩, True.intro⟩, step22672⟩, True.intro⟩, step22673⟩, step22674⟩, step22675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22676 : Forces 13 101 9 [1,2,0,0,0,7,5,0,0,0,4,6] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step22677 : Forces 13 101 9 [1,2,8,0,0,7,5,0,0,0,4,6] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step51011 : Forces 13 101 10 [1,2,0,8,0,7,5,0,0,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step51012 : Forces 13 101 10 [1,2,9,8,0,7,5,0,0,0,4,6] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step51013 : Forces 13 101 10 [1,2,0,8,9,7,5,0,0,0,4,6] [] Required := by
  refine priced 84 [(1,p 0x19659310716830a4144a083c718838c2),(3,p 0x196592d0714830941442083c718838c2),(4,p 0x6594c941c420c24418820c2)] ?_
  decide +kernel

theorem step51014 : Forces 13 101 10 [1,2,0,8,0,7,5,9,0,0,4,6] [] Required := by
  refine priced 10003 [(556,p 0x1964a4a04a4e252622394824418820c2),(1111,p 0xcae4a5025271e314824418820c2),(555,p 0xa528294a)] ?_
  decide +kernel

theorem step51015 : Forces 13 101 10 [1,2,0,8,0,7,5,0,9,0,4,6] [] Required := by
  refine priced 10003 [(476,p 0x1931492a4a0e25061e39482c518828c2),(953,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step51016 : Forces 13 101 10 [1,2,0,8,0,7,5,0,0,9,4,6] [] Required := by
  refine priced 10002 [(833,p 0xcaa4a0e21061e394824418820c2),(834,p 0xba64a0e21061e314824418820c2),(833,p 0x8420294a)] ?_
  decide +kernel

theorem step22678 : Forces 13 101 9 [1,2,0,8,0,7,5,0,0,0,4,6] [] Required := by
  refine splitGap ?_ step51011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51012⟩, True.intro⟩, step51013⟩, True.intro⟩, True.intro⟩, step51014⟩, step51015⟩, step51016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51017 : Forces 13 101 10 [1,2,0,0,8,7,5,0,0,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step51018 : Forces 13 101 10 [1,2,9,0,8,7,5,0,0,0,4,6] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step51019 : Forces 13 101 10 [1,2,0,9,8,7,5,0,0,0,4,6] [] Required := by
  refine priced 84 [(1,p 0x19659310716830a4144a083c718838c2),(3,p 0x196592d0714830941442083c718838c2),(4,p 0x6594c941c420c24418820c2)] ?_
  decide +kernel

theorem step51020 : Forces 13 101 10 [1,2,0,0,8,7,5,9,0,0,4,6] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step166348 : Forces 13 101 12 [1,2,0,0,8,7,5,0,9,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step166349 : Forces 13 101 12 [1,2,11,0,8,7,5,0,9,0,4,6] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step166350 : Forces 13 101 12 [1,2,0,11,8,7,5,0,9,0,4,6] [] Required := by
  refine priced 10002 [(196,p 0xc98a49931071683094144a083c718838c2),(196,p 0x64c524a928389418420a24418820c2),(981,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step166351 : Forces 13 101 12 [1,2,0,0,8,7,5,11,9,0,4,6] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step166352 : Forces 13 101 12 [1,2,0,0,8,7,5,0,9,11,4,6] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step101360 : Forces 13 101 11 [1,2,0,0,8,7,5,0,9,0,4,6] [] Required := by
  refine splitGap ?_ step166348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166349⟩, step166350⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166351⟩, True.intro⟩, step166352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51021 : Forces 13 101 10 [1,2,0,0,8,7,5,0,9,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101360
  decide +kernel

theorem step51022 : Forces 13 101 10 [1,2,0,0,8,7,5,0,0,9,4,6] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(1667,p 0x1544841c2908)] ?_
  decide +kernel

theorem step22679 : Forces 13 101 9 [1,2,0,0,8,7,5,0,0,0,4,6] [] Required := by
  refine splitGap ?_ step51017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51018⟩, step51019⟩, True.intro⟩, True.intro⟩, True.intro⟩, step51020⟩, step51021⟩, step51022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51023 : Forces 13 101 10 [1,2,0,0,0,7,5,8,0,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step51024 : Forces 13 101 10 [1,2,9,0,0,7,5,8,0,0,4,6] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step51025 : Forces 13 101 10 [1,2,0,9,0,7,5,8,0,0,4,6] [] Required := by
  refine priced 10003 [(556,p 0x1964a4a04a4e252622394824418820c2),(1111,p 0xcae4a5025271e314824418820c2),(555,p 0xa528294a)] ?_
  decide +kernel

theorem step51026 : Forces 13 101 10 [1,2,0,0,9,7,5,8,0,0,4,6] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step51027 : Forces 13 101 10 [1,2,0,0,0,7,5,8,9,0,4,6] [] Required := by
  refine priced 6 [(1,p 0x64b524529044d24418820c2)] ?_
  decide +kernel

theorem step51028 : Forces 13 101 10 [1,2,0,0,0,7,5,8,0,9,4,6] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step22680 : Forces 13 101 9 [1,2,0,0,0,7,5,8,0,0,4,6] [] Required := by
  refine splitGap ?_ step51023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51024⟩, step51025⟩, step51026⟩, True.intro⟩, True.intro⟩, True.intro⟩, step51027⟩, step51028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51029 : Forces 13 101 10 [1,2,0,0,0,7,5,0,8,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step51030 : Forces 13 101 10 [1,2,9,0,0,7,5,0,8,0,4,6] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step51031 : Forces 13 101 10 [1,2,0,9,0,7,5,0,8,0,4,6] [] Required := by
  refine priced 10003 [(476,p 0x1931492a4a0e25061e39482c518828c2),(953,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step166353 : Forces 13 101 12 [1,2,0,0,9,7,5,0,8,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step166354 : Forces 13 101 12 [1,2,11,0,9,7,5,0,8,0,4,6] [] Required := by
  refine priced 10002 [(1429,p 0x64c524992838841868841842082102),(1428,p 0x529444841c2108)] ?_
  decide +kernel

theorem step166355 : Forces 13 101 12 [1,2,0,11,9,7,5,0,8,0,4,6] [] Required := by
  refine priced 10002 [(196,p 0xc98a49931071683094144a083c718838c2),(196,p 0x64c524a928389418420a24418820c2),(981,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step166356 : Forces 13 101 12 [1,2,0,0,9,7,5,11,8,0,4,6] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step166357 : Forces 13 101 12 [1,2,0,0,9,7,5,0,8,11,4,6] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step101361 : Forces 13 101 11 [1,2,0,0,9,7,5,0,8,0,4,6] [] Required := by
  refine splitGap ?_ step166353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166354⟩, step166355⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166356⟩, True.intro⟩, step166357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51032 : Forces 13 101 10 [1,2,0,0,9,7,5,0,8,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101361
  decide +kernel

theorem step51033 : Forces 13 101 10 [1,2,0,0,0,7,5,9,8,0,4,6] [] Required := by
  refine priced 6 [(1,p 0x64b524529044d24418820c2)] ?_
  decide +kernel

theorem step51034 : Forces 13 101 10 [1,2,0,0,0,7,5,0,8,9,4,6] [] Required := by
  refine priced 10002 [(476,p 0x54941c420c3cd24418820c2),(953,p 0x4c941c420c3cd24418820c2),(476,p 0x4c941c420c3cd1c318818c2)] ?_
  decide +kernel

theorem step22681 : Forces 13 101 9 [1,2,0,0,0,7,5,0,8,0,4,6] [] Required := by
  refine splitGap ?_ step51029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51030⟩, step51031⟩, step51032⟩, True.intro⟩, True.intro⟩, step51033⟩, True.intro⟩, step51034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22682 : Forces 13 101 9 [1,2,0,0,0,7,5,0,0,8,4,6] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step10577 : Forces 13 101 8 [1,2,0,0,0,7,5,0,0,0,4,6] [] Required := by
  refine splitGap ?_ step22676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22677⟩, step22678⟩, step22679⟩, True.intro⟩, True.intro⟩, step22680⟩, step22681⟩, step22682⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
