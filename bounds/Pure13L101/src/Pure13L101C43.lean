import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22557 : Forces 13 101 9 [1,2,0,5,0,0,7,0,0,0,4,6] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step22558 : Forces 13 101 9 [1,2,8,5,0,0,7,0,0,0,4,6] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step22559 : Forces 13 101 9 [1,2,0,5,8,0,7,0,0,0,4,6] [] Required := by
  refine priced 10002 [(641,p 0x32cae520e4c831441882c518828c2),(385,p 0x32caa4a0e44731439882c518828c2),(128,p 0x32ca64a0e447314398824418820c2)] ?_
  decide +kernel

theorem step50693 : Forces 13 101 10 [1,2,0,5,0,8,7,0,0,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step50694 : Forces 13 101 10 [1,2,9,5,0,8,7,0,0,0,4,6] [] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step50695 : Forces 13 101 10 [1,2,0,5,9,8,7,0,0,0,4,6] [] Required := by
  refine priced 9999 [(533,p 0x19657290712830841442082c518828c2),(134,p 0xcb29928388418420a2c518828c2),(533,p 0x6594c941c420c24418820c2),(133,p 0x6574c941c420c24418820c2)] ?_
  decide +kernel

theorem step166049 : Forces 13 101 12 [1,2,0,5,0,8,7,9,0,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step166050 : Forces 13 101 12 [1,2,11,5,0,8,7,9,0,0,4,6] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step166051 : Forces 13 101 12 [1,2,0,5,11,8,7,9,0,0,4,6] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step166052 : Forces 13 101 12 [1,2,0,5,0,8,7,9,11,0,4,6] [] Required := by
  refine priced 10002 [(476,p 0x64c52462902d472241482c518828c2),(953,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step166053 : Forces 13 101 12 [1,2,0,5,0,8,7,9,0,11,4,6] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step101292 : Forces 13 101 11 [1,2,0,5,0,8,7,9,0,0,4,6] [] Required := by
  refine splitGap ?_ step166049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166050⟩, True.intro⟩, step166051⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166052⟩, step166053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50696 : Forces 13 101 10 [1,2,0,5,0,8,7,9,0,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101292
  decide +kernel

theorem step50697 : Forces 13 101 10 [1,2,0,5,0,8,7,0,9,0,4,6] [] Required := by
  refine priced 10003 [(476,p 0x1931492a4a0e25061e39482c518828c2),(953,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step166054 : Forces 13 101 12 [1,2,0,5,0,8,7,0,0,9,4,6] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step166055 : Forces 13 101 12 [1,2,11,5,0,8,7,0,0,9,4,6] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step166056 : Forces 13 101 12 [1,2,0,5,11,8,7,0,0,9,4,6] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step253408 : Forces 13 101 13 [1,2,0,5,0,8,7,11,0,9,4,6] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step253409 : Forces 13 101 13 [1,2,12,5,0,8,7,11,0,9,4,6] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step404106 : Forces 13 101 15 [1,2,0,5,12,8,7,11,0,9,4,6] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404107 : Forces 13 101 15 [1,2,14,5,12,8,7,11,0,9,4,6] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step404108 : Forces 13 101 15 [1,2,0,5,12,8,7,11,14,9,4,6] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step349342 : Forces 13 101 14 [1,2,0,5,12,8,7,11,0,9,4,6] [] Required := by
  refine splitGap ?_ step404106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253410 : Forces 13 101 13 [1,2,0,5,12,8,7,11,0,9,4,6] [] Required := by
  refine advance 9 11 ?_ step349342
  decide +kernel

theorem step253411 : Forces 13 101 13 [1,2,0,5,0,8,7,11,12,9,4,6] [] Required := by
  refine priced 9996 [(333,p 0x26414834618830c2),(1000,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step166057 : Forces 13 101 12 [1,2,0,5,0,8,7,11,0,9,4,6] [] Required := by
  refine splitGap ?_ step253408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253409⟩, True.intro⟩, step253410⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253411⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166058 : Forces 13 101 12 [1,2,0,5,0,8,7,0,11,9,4,6] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e21061e39482c418820c2),(1,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step101293 : Forces 13 101 11 [1,2,0,5,0,8,7,0,0,9,4,6] [] Required := by
  refine splitGap ?_ step166054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166055⟩, True.intro⟩, step166056⟩, True.intro⟩, True.intro⟩, step166057⟩, step166058⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50698 : Forces 13 101 10 [1,2,0,5,0,8,7,0,0,9,4,6] [] Required := by
  refine advance 10 12 ?_ step101293
  decide +kernel

theorem step22560 : Forces 13 101 9 [1,2,0,5,0,8,7,0,0,0,4,6] [] Required := by
  refine splitGap ?_ step50693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50694⟩, True.intro⟩, step50695⟩, True.intro⟩, True.intro⟩, step50696⟩, step50697⟩, step50698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50699 : Forces 13 101 10 [1,2,0,5,0,0,7,8,0,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step50700 : Forces 13 101 10 [1,2,9,5,0,0,7,8,0,0,4,6] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step50701 : Forces 13 101 10 [1,2,0,5,9,0,7,8,0,0,4,6] [] Required := by
  refine priced 9 [(1,p 0x1964b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step166059 : Forces 13 101 12 [1,2,0,5,0,9,7,8,0,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step166060 : Forces 13 101 12 [1,2,11,5,0,9,7,8,0,0,4,6] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step166061 : Forces 13 101 12 [1,2,0,5,11,9,7,8,0,0,4,6] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step166062 : Forces 13 101 12 [1,2,0,5,0,9,7,8,11,0,4,6] [] Required := by
  refine priced 10002 [(476,p 0x64c52462902d472241482c518828c2),(953,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step166063 : Forces 13 101 12 [1,2,0,5,0,9,7,8,0,11,4,6] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step101294 : Forces 13 101 11 [1,2,0,5,0,9,7,8,0,0,4,6] [] Required := by
  refine splitGap ?_ step166059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166060⟩, True.intro⟩, step166061⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166062⟩, step166063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50702 : Forces 13 101 10 [1,2,0,5,0,9,7,8,0,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101294
  decide +kernel

theorem step50703 : Forces 13 101 10 [1,2,0,5,0,0,7,8,9,0,4,6] [] Required := by
  refine priced 9 [(1,p 0x19314916a40a51c99e39482c518828c2)] ?_
  decide +kernel

theorem step166064 : Forces 13 101 12 [1,2,0,5,0,0,7,8,0,9,4,6] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step166065 : Forces 13 101 12 [1,2,11,5,0,0,7,8,0,9,4,6] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step166066 : Forces 13 101 12 [1,2,0,5,11,0,7,8,0,9,4,6] [] Required := by
  refine priced 10000 [(278,p 0x64c4a05a4e4c831441882c518828c2),(833,p 0x64b4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step253412 : Forces 13 101 13 [1,2,0,5,0,11,7,8,0,9,4,6] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step253413 : Forces 13 101 13 [1,2,12,5,0,11,7,8,0,9,4,6] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step404109 : Forces 13 101 15 [1,2,0,5,12,11,7,8,0,9,4,6] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404110 : Forces 13 101 15 [1,2,14,5,12,11,7,8,0,9,4,6] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step404111 : Forces 13 101 15 [1,2,0,5,12,11,7,8,14,9,4,6] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step349343 : Forces 13 101 14 [1,2,0,5,12,11,7,8,0,9,4,6] [] Required := by
  refine splitGap ?_ step404109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404110⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404111⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253414 : Forces 13 101 13 [1,2,0,5,12,11,7,8,0,9,4,6] [] Required := by
  refine advance 9 11 ?_ step349343
  decide +kernel

theorem step253415 : Forces 13 101 13 [1,2,0,5,0,11,7,8,12,9,4,6] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step166067 : Forces 13 101 12 [1,2,0,5,0,11,7,8,0,9,4,6] [] Required := by
  refine splitGap ?_ step253412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253413⟩, True.intro⟩, step253414⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253415⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166068 : Forces 13 101 12 [1,2,0,5,0,0,7,8,11,9,4,6] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step101295 : Forces 13 101 11 [1,2,0,5,0,0,7,8,0,9,4,6] [] Required := by
  refine splitGap ?_ step166064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166065⟩, True.intro⟩, step166066⟩, step166067⟩, True.intro⟩, True.intro⟩, step166068⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50704 : Forces 13 101 10 [1,2,0,5,0,0,7,8,0,9,4,6] [] Required := by
  refine advance 10 12 ?_ step101295
  decide +kernel

theorem step22561 : Forces 13 101 9 [1,2,0,5,0,0,7,8,0,0,4,6] [] Required := by
  refine splitGap ?_ step50699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50700⟩, True.intro⟩, step50701⟩, step50702⟩, True.intro⟩, True.intro⟩, step50703⟩, step50704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22562 : Forces 13 101 9 [1,2,0,5,0,0,7,0,8,0,4,6] [] Required := by
  refine priced 16 [(1,p 0x3262925ca41c99e39482c518828c2),(1,p 0x32629254941c99e39482c418820c2)] ?_
  decide +kernel

theorem step50705 : Forces 13 101 10 [1,2,0,5,0,0,7,0,0,8,4,6] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step50706 : Forces 13 101 10 [1,2,9,5,0,0,7,0,0,8,4,6] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step50707 : Forces 13 101 10 [1,2,0,5,9,0,7,0,0,8,4,6] [] Required := by
  refine priced 9 [(1,p 0xcae520e44731439882c518828c2),(1,p 0x8420318c),(1,p 0x318c)] ?_
  decide +kernel

theorem step166069 : Forces 13 101 12 [1,2,0,5,0,9,7,0,0,8,4,6] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step166070 : Forces 13 101 12 [1,2,11,5,0,9,7,0,0,8,4,6] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step166071 : Forces 13 101 12 [1,2,0,5,11,9,7,0,0,8,4,6] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step166072 : Forces 13 101 12 [1,2,0,5,0,9,7,11,0,8,4,6] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step166073 : Forces 13 101 12 [1,2,0,5,0,9,7,0,11,8,4,6] [] Required := by
  refine priced 10002 [(1667,p 0x264a0e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step101296 : Forces 13 101 11 [1,2,0,5,0,9,7,0,0,8,4,6] [] Required := by
  refine splitGap ?_ step166069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166070⟩, True.intro⟩, step166071⟩, True.intro⟩, True.intro⟩, step166072⟩, step166073⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50708 : Forces 13 101 10 [1,2,0,5,0,9,7,0,0,8,4,6] [] Required := by
  refine advance 10 12 ?_ step101296
  decide +kernel

theorem step166074 : Forces 13 101 12 [1,2,0,5,0,0,7,9,0,8,4,6] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step166075 : Forces 13 101 12 [1,2,11,5,0,0,7,9,0,8,4,6] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step166076 : Forces 13 101 12 [1,2,0,5,11,0,7,9,0,8,4,6] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step166077 : Forces 13 101 12 [1,2,0,5,0,11,7,9,0,8,4,6] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step166078 : Forces 13 101 12 [1,2,0,5,0,0,7,9,11,8,4,6] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step101297 : Forces 13 101 11 [1,2,0,5,0,0,7,9,0,8,4,6] [] Required := by
  refine splitGap ?_ step166074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166075⟩, True.intro⟩, step166076⟩, step166077⟩, True.intro⟩, True.intro⟩, step166078⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50709 : Forces 13 101 10 [1,2,0,5,0,0,7,9,0,8,4,6] [] Required := by
  refine advance 10 12 ?_ step101297
  decide +kernel

theorem step50710 : Forces 13 101 10 [1,2,0,5,0,0,7,0,9,8,4,6] [] Required := by
  refine priced 10003 [(714,p 0x5ca41c89e39482c518820c2),(715,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step22563 : Forces 13 101 9 [1,2,0,5,0,0,7,0,0,8,4,6] [] Required := by
  refine splitGap ?_ step50705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50706⟩, True.intro⟩, step50707⟩, step50708⟩, True.intro⟩, step50709⟩, step50710⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10545 : Forces 13 101 8 [1,2,0,5,0,0,7,0,0,0,4,6] [] Required := by
  refine splitGap ?_ step22557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22558⟩, True.intro⟩, step22559⟩, step22560⟩, True.intro⟩, step22561⟩, step22562⟩, step22563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22564 : Forces 13 101 9 [1,2,0,5,0,0,0,7,0,0,4,6] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step22565 : Forces 13 101 9 [1,2,8,5,0,0,0,7,0,0,4,6] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step22566 : Forces 13 101 9 [1,2,0,5,8,0,0,7,0,0,4,6] [] Required := by
  refine priced 21 [(1,p 0x32c9894174c8314418834618830c2),(1,p 0x32c96941544831439882c518828c2)] ?_
  decide +kernel

theorem step50711 : Forces 13 101 10 [1,2,0,5,0,8,0,7,0,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step50712 : Forces 13 101 10 [1,2,9,5,0,8,0,7,0,0,4,6] [] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step50713 : Forces 13 101 10 [1,2,0,5,9,8,0,7,0,0,4,6] [] Required := by
  refine priced 9997 [(476,p 0x1964c4a0a92730839441c834618830c2),(476,p 0x1964c4a0992730839439c82c518828c2),(477,p 0xa52839ce)] ?_
  decide +kernel

theorem step166079 : Forces 13 101 12 [1,2,0,5,0,8,9,7,0,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step166080 : Forces 13 101 12 [1,2,11,5,0,8,9,7,0,0,4,6] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step166081 : Forces 13 101 12 [1,2,0,5,11,8,9,7,0,0,4,6] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step253416 : Forces 13 101 13 [1,2,0,5,0,8,9,7,11,0,4,6] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step253417 : Forces 13 101 13 [1,2,12,5,0,8,9,7,11,0,4,6] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step253418 : Forces 13 101 13 [1,2,0,5,12,8,9,7,11,0,4,6] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step253419 : Forces 13 101 13 [1,2,0,5,0,8,9,7,11,12,4,6] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step166082 : Forces 13 101 12 [1,2,0,5,0,8,9,7,11,0,4,6] [] Required := by
  refine splitGap ?_ step253416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253417⟩, True.intro⟩, step253418⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253420 : Forces 13 101 13 [1,2,0,5,0,8,9,7,0,11,4,6] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step253421 : Forces 13 101 13 [1,2,12,5,0,8,9,7,0,11,4,6] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step253422 : Forces 13 101 13 [1,2,0,5,12,8,9,7,0,11,4,6] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step253423 : Forces 13 101 13 [1,2,0,5,0,8,9,7,12,11,4,6] [] Required := by
  refine priced 9996 [(185,p 0x26414834618830c2),(741,p 0x22314824418820c2),(555,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step166083 : Forces 13 101 12 [1,2,0,5,0,8,9,7,0,11,4,6] [] Required := by
  refine splitGap ?_ step253420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253421⟩, True.intro⟩, step253422⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101298 : Forces 13 101 11 [1,2,0,5,0,8,9,7,0,0,4,6] [] Required := by
  refine splitGap ?_ step166079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166080⟩, True.intro⟩, step166081⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166082⟩, step166083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50714 : Forces 13 101 10 [1,2,0,5,0,8,9,7,0,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101298
  decide +kernel

theorem step50715 : Forces 13 101 10 [1,2,0,5,0,8,0,7,9,0,4,6] [] Required := by
  refine priced 10000 [(769,p 0x19314918a41524e622394834518828c2),(385,p 0x192d4914a41324e61a314824418820c2)] ?_
  decide +kernel

theorem step166084 : Forces 13 101 12 [1,2,0,5,0,8,0,7,0,9,4,6] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step166085 : Forces 13 101 12 [1,2,11,5,0,8,0,7,0,9,4,6] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step166086 : Forces 13 101 12 [1,2,0,5,11,8,0,7,0,9,4,6] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step166087 : Forces 13 101 12 [1,2,0,5,0,8,11,7,0,9,4,6] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step166088 : Forces 13 101 12 [1,2,0,5,0,8,0,7,11,9,4,6] [] Required := by
  refine priced 10002 [(465,p 0x1724e622414834518828c2),(233,p 0x1324e61e394834518828c2),(232,p 0x1324e61a31482c418820c2),(233,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step101299 : Forces 13 101 11 [1,2,0,5,0,8,0,7,0,9,4,6] [] Required := by
  refine splitGap ?_ step166084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166085⟩, True.intro⟩, step166086⟩, True.intro⟩, step166087⟩, True.intro⟩, step166088⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50716 : Forces 13 101 10 [1,2,0,5,0,8,0,7,0,9,4,6] [] Required := by
  refine advance 10 12 ?_ step101299
  decide +kernel

theorem step22567 : Forces 13 101 9 [1,2,0,5,0,8,0,7,0,0,4,6] [] Required := by
  refine splitGap ?_ step50711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50712⟩, True.intro⟩, step50713⟩, True.intro⟩, step50714⟩, True.intro⟩, step50715⟩, step50716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50717 : Forces 13 101 10 [1,2,0,5,0,0,8,7,0,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step50718 : Forces 13 101 10 [1,2,9,5,0,0,8,7,0,0,4,6] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step50719 : Forces 13 101 10 [1,2,0,5,9,0,8,7,0,0,4,6] [] Required := by
  refine priced 9 [(1,p 0x1964b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step166089 : Forces 13 101 12 [1,2,0,5,0,9,8,7,0,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step166090 : Forces 13 101 12 [1,2,11,5,0,9,8,7,0,0,4,6] [] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step166091 : Forces 13 101 12 [1,2,0,5,11,9,8,7,0,0,4,6] [] Required := by
  refine priced 10000 [(455,p 0x32c98940b49c4a4c34618828c2),(454,p 0x32c98940949c4a4c34618828c2)] ?_
  decide +kernel

theorem step166092 : Forces 13 101 12 [1,2,0,5,0,9,8,7,11,0,4,6] [] Required := by
  refine priced 10002 [(476,p 0x64c52462902d472241482c518828c2),(953,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step166093 : Forces 13 101 12 [1,2,0,5,0,9,8,7,0,11,4,6] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step101300 : Forces 13 101 11 [1,2,0,5,0,9,8,7,0,0,4,6] [] Required := by
  refine splitGap ?_ step166089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166090⟩, True.intro⟩, step166091⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166092⟩, step166093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50720 : Forces 13 101 10 [1,2,0,5,0,9,8,7,0,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101300
  decide +kernel

theorem step50721 : Forces 13 101 10 [1,2,0,5,0,0,8,7,9,0,4,6] [] Required := by
  refine priced 9 [(1,p 0x19314916a40a51c99e39482c518828c2)] ?_
  decide +kernel

theorem step166094 : Forces 13 101 12 [1,2,0,5,0,0,8,7,0,9,4,6] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step166095 : Forces 13 101 12 [1,2,11,5,0,0,8,7,0,9,4,6] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step166096 : Forces 13 101 12 [1,2,0,5,11,0,8,7,0,9,4,6] [] Required := by
  refine priced 10000 [(278,p 0x64c4a05a4e4c831441882c518828c2),(833,p 0x64b4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step166097 : Forces 13 101 12 [1,2,0,5,0,11,8,7,0,9,4,6] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step166098 : Forces 13 101 12 [1,2,0,5,0,0,8,7,11,9,4,6] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step101301 : Forces 13 101 11 [1,2,0,5,0,0,8,7,0,9,4,6] [] Required := by
  refine splitGap ?_ step166094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166095⟩, True.intro⟩, step166096⟩, step166097⟩, True.intro⟩, True.intro⟩, step166098⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50722 : Forces 13 101 10 [1,2,0,5,0,0,8,7,0,9,4,6] [] Required := by
  refine advance 10 12 ?_ step101301
  decide +kernel

theorem step22568 : Forces 13 101 9 [1,2,0,5,0,0,8,7,0,0,4,6] [] Required := by
  refine splitGap ?_ step50717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50718⟩, True.intro⟩, step50719⟩, step50720⟩, True.intro⟩, True.intro⟩, step50721⟩, step50722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22569 : Forces 13 101 9 [1,2,0,5,0,0,0,7,8,0,4,6] [] Required := by
  refine priced 10000 [(256,p 0x32629231482a9a2394834618830c2),(513,p 0x32629231482a9a239482c518828c2),(385,p 0x325a9229482689a314824418820c2),(384,p 0x1e318c)] ?_
  decide +kernel

theorem step50723 : Forces 13 101 10 [1,2,0,5,0,0,0,7,0,8,4,6] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step50724 : Forces 13 101 10 [1,2,9,5,0,0,0,7,0,8,4,6] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step50725 : Forces 13 101 10 [1,2,0,5,9,0,0,7,0,8,4,6] [] Required := by
  refine priced 9 [(1,p 0xc98941344731431882c518828c2),(3,p 0x1e318c)] ?_
  decide +kernel

theorem step166099 : Forces 13 101 12 [1,2,0,5,0,9,0,7,0,8,4,6] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step166100 : Forces 13 101 12 [1,2,11,5,0,9,0,7,0,8,4,6] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step166101 : Forces 13 101 12 [1,2,0,5,11,9,0,7,0,8,4,6] [] Required := by
  refine priced 9 [(1,p 0x64c4a0990730839439c82c518828c2),(1,p 0x39ce)] ?_
  decide +kernel

theorem step166102 : Forces 13 101 12 [1,2,0,5,0,9,11,7,0,8,4,6] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step166103 : Forces 13 101 12 [1,2,0,5,0,9,0,7,11,8,4,6] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step101302 : Forces 13 101 11 [1,2,0,5,0,9,0,7,0,8,4,6] [] Required := by
  refine splitGap ?_ step166099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166100⟩, True.intro⟩, step166101⟩, True.intro⟩, step166102⟩, True.intro⟩, step166103⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50726 : Forces 13 101 10 [1,2,0,5,0,9,0,7,0,8,4,6] [] Required := by
  refine advance 10 12 ?_ step101302
  decide +kernel

theorem step166104 : Forces 13 101 12 [1,2,0,5,0,0,9,7,0,8,4,6] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step166105 : Forces 13 101 12 [1,2,11,5,0,0,9,7,0,8,4,6] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step166106 : Forces 13 101 12 [1,2,0,5,11,0,9,7,0,8,4,6] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step349344 : Forces 13 101 14 [1,2,0,5,0,11,9,7,0,8,4,6] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step349345 : Forces 13 101 14 [1,2,13,5,0,11,9,7,0,8,4,6] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step349346 : Forces 13 101 14 [1,2,0,5,13,11,9,7,0,8,4,6] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step349347 : Forces 13 101 14 [1,2,0,5,0,11,9,7,13,8,4,6] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step253424 : Forces 13 101 13 [1,2,0,5,0,11,9,7,0,8,4,6] [] Required := by
  refine splitGap ?_ step349344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349345⟩, True.intro⟩, step349346⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349347⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166107 : Forces 13 101 12 [1,2,0,5,0,11,9,7,0,8,4,6] [] Required := by
  refine advance 9 11 ?_ step253424
  decide +kernel

theorem step166108 : Forces 13 101 12 [1,2,0,5,0,0,9,7,11,8,4,6] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step101303 : Forces 13 101 11 [1,2,0,5,0,0,9,7,0,8,4,6] [] Required := by
  refine splitGap ?_ step166104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166105⟩, True.intro⟩, step166106⟩, step166107⟩, True.intro⟩, True.intro⟩, step166108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50727 : Forces 13 101 10 [1,2,0,5,0,0,9,7,0,8,4,6] [] Required := by
  refine advance 10 12 ?_ step101303
  decide +kernel

theorem step50728 : Forces 13 101 10 [1,2,0,5,0,0,0,7,9,8,4,6] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step22570 : Forces 13 101 9 [1,2,0,5,0,0,0,7,0,8,4,6] [] Required := by
  refine splitGap ?_ step50723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50724⟩, True.intro⟩, step50725⟩, step50726⟩, step50727⟩, True.intro⟩, step50728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10546 : Forces 13 101 8 [1,2,0,5,0,0,0,7,0,0,4,6] [] Required := by
  refine splitGap ?_ step22564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22565⟩, True.intro⟩, step22566⟩, step22567⟩, step22568⟩, True.intro⟩, step22569⟩, step22570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10547 : Forces 13 101 8 [1,2,0,5,0,0,0,0,7,0,4,6] [] Required := by
  refine priced 16 [(1,p 0x64c524ba699e39482c518828c2),(1,p 0x64c524ba699e39482c418820c2)] ?_
  decide +kernel

theorem step22571 : Forces 13 101 9 [1,2,0,5,0,0,0,0,0,7,4,6] [8] Required := by
  refine priced 18 [(1,p 0x32ca69a239482c518828c2),(1,p 0x329a689e314824418820c2),(1,p 0x269a279a29481c318818c2)] ?_
  decide +kernel

theorem step22572 : Forces 13 101 9 [1,2,8,5,0,0,0,0,0,7,4,6] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step22573 : Forces 13 101 9 [1,2,0,5,8,0,0,0,0,7,4,6] [] Required := by
  refine priced 9 [(1,p 0x195d344731439882c518828c2),(1,p 0x2689e318c),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step22574 : Forces 13 101 9 [1,2,0,5,0,8,0,0,0,7,4,6] [] Required := by
  refine priced 10002 [(1667,p 0x1955120e61e314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step50729 : Forces 13 101 10 [1,2,0,5,0,0,8,0,0,7,4,6] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step50730 : Forces 13 101 10 [1,2,9,5,0,0,8,0,0,7,4,6] [] Required := by
  refine collision 0 4 9 12 17 ?_
  decide +kernel

theorem step50731 : Forces 13 101 10 [1,2,0,5,9,0,8,0,0,7,4,6] [] Required := by
  refine priced 9 [(1,p 0xcae520e44731439882c518828c2),(1,p 0x8420318c),(1,p 0x318c)] ?_
  decide +kernel

theorem step50732 : Forces 13 101 10 [1,2,0,5,0,9,8,0,0,7,4,6] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step50733 : Forces 13 101 10 [1,2,0,5,0,0,8,9,0,7,4,6] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step50734 : Forces 13 101 10 [1,2,0,5,0,0,8,0,9,7,4,6] [] Required := by
  refine priced 10003 [(714,p 0x5ca41c89e39482c518820c2),(715,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step22575 : Forces 13 101 9 [1,2,0,5,0,0,8,0,0,7,4,6] [] Required := by
  refine splitGap ?_ step50729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50730⟩, True.intro⟩, step50731⟩, step50732⟩, True.intro⟩, step50733⟩, step50734⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50735 : Forces 13 101 10 [1,2,0,5,0,0,0,8,0,7,4,6] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step50736 : Forces 13 101 10 [1,2,9,5,0,0,0,8,0,7,4,6] [] Required := by
  refine collision 0 4 9 12 17 ?_
  decide +kernel

theorem step50737 : Forces 13 101 10 [1,2,0,5,9,0,0,8,0,7,4,6] [] Required := by
  refine priced 9 [(1,p 0xc98941344731431882c518828c2),(3,p 0x1e318c)] ?_
  decide +kernel

theorem step50738 : Forces 13 101 10 [1,2,0,5,0,9,0,8,0,7,4,6] [] Required := by
  refine priced 10002 [(833,p 0xc96941120e61e314824418820c2),(834,p 0xb94941120e61e314824418820c2),(1666,p 0x739c294a)] ?_
  decide +kernel

theorem step50739 : Forces 13 101 10 [1,2,0,5,0,0,9,8,0,7,4,6] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step50740 : Forces 13 101 10 [1,2,0,5,0,0,0,8,9,7,4,6] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step22576 : Forces 13 101 9 [1,2,0,5,0,0,0,8,0,7,4,6] [] Required := by
  refine splitGap ?_ step50735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50736⟩, True.intro⟩, step50737⟩, step50738⟩, step50739⟩, True.intro⟩, step50740⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22577 : Forces 13 101 9 [1,2,0,5,0,0,0,0,8,7,4,6] [] Required := by
  refine priced 9999 [(667,p 0xcaa89e39482c518828c2),(666,p 0xaa689e394824418820c2)] ?_
  decide +kernel

theorem step10548 : Forces 13 101 8 [1,2,0,5,0,0,0,0,0,7,4,6] [] Required := by
  refine splitGap ?_ step22571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22572⟩, True.intro⟩, step22573⟩, step22574⟩, step22575⟩, step22576⟩, step22577⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4230 : Forces 13 101 7 [1,2,0,0,5,0,0,0,0,0,4,0] [6] Required := by
  refine priced 18 [(1,p 0x64c62ccb2ca6990628f2c518828c2),(1,p 0x64c62ccb29a688e628d24418820c2),(1,p 0x64c62cca69a278c628b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step4231 : Forces 13 101 7 [1,2,6,0,5,0,0,0,0,0,4,0] [] Required := by
  refine priced 33 [(1,p 0x3263166596574c931478c41862083102),(2,p 0x32631665955344731458a41852082902),(2,p 0x3263166534d13c63142908),(2,p 0x64c62caa689e318c)] ?_
  decide +kernel

theorem step4232 : Forces 13 101 7 [1,2,0,6,5,0,0,0,0,0,4,0] [] Required := by
  refine priced 100 [(1,p 0x3263166596534c831441883c718828c2),(8,p 0x3263166596534c831439882c518828c2),(1,p 0x3263166594d344831439882c518828c2),(1,p 0x326316659451447314318824418820c2),(46,p 0x6318)] ?_
  decide +kernel

theorem step4233 : Forces 13 101 7 [1,2,0,0,5,6,0,0,0,0,4,0] [] Required := by
  refine priced 10001 [(521,p 0x32631665965724e612729134618830c2),(104,p 0x3263166595d320e610728f34618830c2),(521,p 0x3263166574d11ce60e728b1c318818c2),(312,p 0x64c62cba688e73891c318818c2)] ?_
  decide +kernel

theorem step4234 : Forces 13 101 7 [1,2,0,0,5,0,6,0,0,0,4,0] [] Required := by
  refine priced 33 [(2,p 0x3263166595ca41c990628f2c518828c2),(1,p 0x32631665954941c890628d2c518828c2),(2,p 0x3263166554c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step4235 : Forces 13 101 7 [1,2,0,0,5,0,0,6,0,0,4,0] [] Required := by
  refine priced 9997 [(256,p 0x32631665931282e992629134618830c2),(257,p 0x32631665931282a990628f2c518828c2),(256,p 0x326316659312826890628d2c518828c2),(769,p 0x32631665325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step4236 : Forces 13 101 7 [1,2,0,0,5,0,0,0,6,0,4,0] [] Required := by
  refine priced 10001 [(417,p 0x32631664c524cae992628f34618830c2),(208,p 0x32631664c524ba6990628d2c518828c2),(208,p 0x32631664c524ba688e628d2c518828c2),(417,p 0x32631664b5249a278e628b1c318818c2),(417,p 0xc63039ce)] ?_
  decide +kernel

theorem step4237 : Forces 13 101 7 [1,2,0,0,5,0,0,0,0,6,4,0] [] Required := by
  refine priced 10000 [(833,p 0x326316318a32ba6890628f2c518828c2),(834,p 0x326316318a2e9a278c628b1c318818c2),(833,p 0x64c62c89e318c)] ?_
  decide +kernel

theorem step10549 : Forces 13 101 8 [1,2,0,0,5,0,0,0,0,0,4,6] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f2c518828c2),(1,p 0xcb29a688e628d24418820c2),(1,p 0xca69a278c628b1c318818c2)] ?_
  decide +kernel

theorem step10550 : Forces 13 101 8 [1,2,7,0,5,0,0,0,0,0,4,6] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

theorem step10551 : Forces 13 101 8 [1,2,0,7,5,0,0,0,0,0,4,6] [] Required := by
  refine priced 9999 [(219,p 0x6596574c8314418834618830c2),(491,p 0x6596534c831439882c518828c2),(328,p 0x65955344731439882c518828c2),(164,p 0xba689e318c),(109,p 0xb52889e318c),(164,p 0x2d4a1e318c)] ?_
  decide +kernel

end Pure13L101
