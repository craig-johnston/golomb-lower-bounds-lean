import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31393 : Forces 13 101 9 [1,0,0,6,0,0,7,4,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65931281293934472905962882),(1,p 0x65925281293913c62904922082),(1,p 0x32992940f34529038e1882)] ?_
  decide +kernel

theorem step121861 : Forces 13 101 11 [1,8,0,6,0,0,7,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step283248 : Forces 13 101 13 [1,8,10,6,0,0,7,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step283249 : Forces 13 101 13 [1,8,10,6,12,0,7,4,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step283250 : Forces 13 101 13 [1,8,10,6,0,12,7,4,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step283251 : Forces 13 101 13 [1,8,10,6,0,0,7,4,12,0,2,3] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step283252 : Forces 13 101 13 [1,8,10,6,0,0,7,4,0,12,2,3] [] Required := by
  refine priced 10000 [(1667,p 0x4c94a079a2948),(1666,p 0x4c94a07962948),(1667,p 0x1325281a294a)] ?_
  decide +kernel

theorem step194506 : Forces 13 101 12 [1,8,10,6,0,0,7,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283249⟩, step283250⟩, True.intro⟩, True.intro⟩, step283251⟩, step283252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121862 : Forces 13 101 11 [1,8,10,6,0,0,7,4,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step194506
  decide +kernel

theorem step283253 : Forces 13 101 13 [1,8,0,6,10,0,7,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step365762 : Forces 13 101 14 [1,8,12,6,10,0,7,4,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step365763 : Forces 13 101 14 [1,8,12,6,10,13,7,4,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step365764 : Forces 13 101 14 [1,8,12,6,10,0,7,4,13,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c99062883103186)] ?_
  decide +kernel

theorem step365765 : Forces 13 101 14 [1,8,12,6,10,0,7,4,0,13,2,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step283254 : Forces 13 101 13 [1,8,12,6,10,0,7,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step365762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365763⟩, True.intro⟩, True.intro⟩, step365764⟩, step365765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365766 : Forces 13 101 14 [1,8,0,6,10,12,7,4,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step365767 : Forces 13 101 14 [1,8,13,6,10,12,7,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step365768 : Forces 13 101 14 [1,8,0,6,10,12,7,4,13,0,2,3] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e34518828c2)] ?_
  decide +kernel

theorem step412574 : Forces 13 101 15 [1,8,0,6,10,12,7,4,0,13,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step412575 : Forces 13 101 15 [1,8,14,6,10,12,7,4,0,13,2,3] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step412576 : Forces 13 101 15 [1,8,0,6,10,12,7,4,14,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step365769 : Forces 13 101 14 [1,8,0,6,10,12,7,4,0,13,2,3] [] Required := by
  refine splitGap ?_ step412574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412575⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412576⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283255 : Forces 13 101 13 [1,8,0,6,10,12,7,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step365766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365767⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365768⟩, step365769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283256 : Forces 13 101 13 [1,8,0,6,10,0,7,4,12,0,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step365770 : Forces 13 101 14 [1,8,0,6,10,0,7,4,0,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step435998 : Forces 13 101 16 [1,8,13,6,10,0,7,4,0,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step435999 : Forces 13 101 16 [1,8,13,6,10,15,7,4,0,12,2,3] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step436000 : Forces 13 101 16 [1,8,13,6,10,0,7,4,15,12,2,3] [] Required := by
  refine collision 2 5 8 11 29 ?_
  decide +kernel

theorem step412577 : Forces 13 101 15 [1,8,13,6,10,0,7,4,0,12,2,3] [] Required := by
  refine splitGap ?_ step435998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435999⟩, True.intro⟩, True.intro⟩, step436000⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365771 : Forces 13 101 14 [1,8,13,6,10,0,7,4,0,12,2,3] [] Required := by
  refine advance 9 11 ?_ step412577
  decide +kernel

theorem step436001 : Forces 13 101 16 [1,8,0,6,10,13,7,4,0,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step436002 : Forces 13 101 16 [1,8,15,6,10,13,7,4,0,12,2,3] [] Required := by
  refine collision 0 3 5 8 24 ?_
  decide +kernel

theorem step436003 : Forces 13 101 16 [1,8,0,6,10,13,7,4,15,12,2,3] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step412578 : Forces 13 101 15 [1,8,0,6,10,13,7,4,0,12,2,3] [] Required := by
  refine splitGap ?_ step436001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436003⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365772 : Forces 13 101 14 [1,8,0,6,10,13,7,4,0,12,2,3] [] Required := by
  refine advance 9 11 ?_ step412578
  decide +kernel

theorem step365773 : Forces 13 101 14 [1,8,0,6,10,0,7,4,13,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step283257 : Forces 13 101 13 [1,8,0,6,10,0,7,4,0,12,2,3] [] Required := by
  refine splitGap ?_ step365770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365771⟩, True.intro⟩, True.intro⟩, step365772⟩, True.intro⟩, True.intro⟩, step365773⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194507 : Forces 13 101 12 [1,8,0,6,10,0,7,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283254⟩, True.intro⟩, True.intro⟩, step283255⟩, True.intro⟩, True.intro⟩, step283256⟩, step283257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121863 : Forces 13 101 11 [1,8,0,6,10,0,7,4,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step194507
  decide +kernel

theorem step283258 : Forces 13 101 13 [1,8,0,6,0,10,7,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step283259 : Forces 13 101 13 [1,8,12,6,0,10,7,4,0,0,2,3] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step365774 : Forces 13 101 14 [1,8,0,6,12,10,7,4,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step365775 : Forces 13 101 14 [1,8,13,6,12,10,7,4,0,0,2,3] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step365776 : Forces 13 101 14 [1,8,0,6,12,10,7,4,13,0,2,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step365777 : Forces 13 101 14 [1,8,0,6,12,10,7,4,0,13,2,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step283260 : Forces 13 101 13 [1,8,0,6,12,10,7,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step365774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365775⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365776⟩, step365777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365778 : Forces 13 101 14 [1,8,0,6,0,10,7,4,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step365779 : Forces 13 101 14 [1,8,13,6,0,10,7,4,12,0,2,3] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step365780 : Forces 13 101 14 [1,8,0,6,13,10,7,4,12,0,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step365781 : Forces 13 101 14 [1,8,0,6,0,10,7,4,12,13,2,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step283261 : Forces 13 101 13 [1,8,0,6,0,10,7,4,12,0,2,3] [] Required := by
  refine splitGap ?_ step365778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365779⟩, True.intro⟩, step365780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283262 : Forces 13 101 13 [1,8,0,6,0,10,7,4,0,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step194508 : Forces 13 101 12 [1,8,0,6,0,10,7,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283259⟩, True.intro⟩, step283260⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283261⟩, step283262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121864 : Forces 13 101 11 [1,8,0,6,0,10,7,4,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step194508
  decide +kernel

theorem step121865 : Forces 13 101 11 [1,8,0,6,0,0,7,4,10,0,2,3] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c9a2414834518828c2),(834,p 0x631818c6),(833,p 0x18c6)] ?_
  decide +kernel

theorem step121866 : Forces 13 101 11 [1,8,0,6,0,0,7,4,0,10,2,3] [] Required := by
  refine priced 9998 [(714,p 0xc98940c49c9a239482c518828c2),(715,p 0x4a5234529418c6),(2142,p 0x34529418c6),(715,p 0x631818c6)] ?_
  decide +kernel

theorem step66526 : Forces 13 101 10 [1,8,0,6,0,0,7,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121862⟩, True.intro⟩, step121863⟩, step121864⟩, True.intro⟩, True.intro⟩, step121865⟩, step121866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31394 : Forces 13 101 9 [1,8,0,6,0,0,7,4,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66526
  decide +kernel

theorem step66527 : Forces 13 101 10 [1,0,8,6,0,0,7,4,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step66528 : Forces 13 101 10 [1,9,8,6,0,0,7,4,0,0,2,3] [] Required := by
  refine priced 10000 [(1667,p 0x32992940949c89a2948),(1666,p 0x194c94a07962948),(1667,p 0x94a4294a)] ?_
  decide +kernel

theorem step66529 : Forces 13 101 10 [1,0,8,6,9,0,7,4,0,0,2,3] [] Required := by
  refine priced 10003 [(667,p 0x1964c4a0624e4c831441881cc3162882),(333,p 0x653252812939118c5122082),(333,p 0x324a521cc60e1882),(667,p 0xa1082)] ?_
  decide +kernel

theorem step121867 : Forces 13 101 11 [1,0,8,6,0,9,7,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step121868 : Forces 13 101 11 [1,10,8,6,0,9,7,4,0,0,2,3] [] Required := by
  refine collision 0 2 6 8 11 ?_
  decide +kernel

theorem step121869 : Forces 13 101 11 [1,0,8,6,10,9,7,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step121870 : Forces 13 101 11 [1,0,8,6,0,9,7,4,10,0,2,3] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step121871 : Forces 13 101 11 [1,0,8,6,0,9,7,4,0,10,2,3] [] Required := by
  refine priced 10 [(1,p 0x64c4a04a4e252622394818a3122082),(1,p 0x14a50a1082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step66530 : Forces 13 101 10 [1,0,8,6,0,9,7,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121868⟩, True.intro⟩, True.intro⟩, step121869⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121870⟩, step121871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66531 : Forces 13 101 10 [1,0,8,6,0,0,7,4,9,0,2,3] [] Required := by
  refine priced 10000 [(545,p 0x19314918a40c51c9a241481ca3162882),(182,p 0x64b52489a294814a3122082),(455,p 0x64a52489a294814a3122082),(182,p 0x32529244b14a4122082),(363,p 0x18c60a1082)] ?_
  decide +kernel

theorem step66532 : Forces 13 101 10 [1,0,8,6,0,0,7,4,0,9,2,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step31395 : Forces 13 101 9 [1,0,8,6,0,0,7,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step66527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66528⟩, True.intro⟩, True.intro⟩, step66529⟩, step66530⟩, True.intro⟩, True.intro⟩, step66531⟩, step66532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66533 : Forces 13 101 10 [1,0,0,6,8,0,7,4,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c99062873105962882),(1,p 0x32c92940949c88e62863104922082),(1,p 0xca64a503c631438e1882)] ?_
  decide +kernel

theorem step283263 : Forces 13 101 13 [1,9,0,6,8,0,7,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step365782 : Forces 13 101 14 [1,9,12,6,8,0,7,4,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step365783 : Forces 13 101 14 [1,9,12,6,8,13,7,4,0,0,2,3] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step365784 : Forces 13 101 14 [1,9,12,6,8,0,7,4,13,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c99062883103186)] ?_
  decide +kernel

theorem step365785 : Forces 13 101 14 [1,9,12,6,8,0,7,4,0,13,2,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step283264 : Forces 13 101 13 [1,9,12,6,8,0,7,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step365782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365783⟩, True.intro⟩, True.intro⟩, step365784⟩, step365785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283265 : Forces 13 101 13 [1,9,0,6,8,12,7,4,0,0,2,3] [] Required := by
  refine priced 9998 [(789,p 0x32c98940b49c4a4c3c518828c2),(132,p 0x195494a04a4e2c418820c2),(395,p 0xb52818c6)] ?_
  decide +kernel

theorem step283266 : Forces 13 101 13 [1,9,0,6,8,0,7,4,12,0,2,3] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520628e4c931441883c518828c2),(416,p 0xc98a48c520628e4c8314418834518828c2)] ?_
  decide +kernel

theorem step283267 : Forces 13 101 13 [1,9,0,6,8,0,7,4,0,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step194509 : Forces 13 101 12 [1,9,0,6,8,0,7,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283264⟩, True.intro⟩, True.intro⟩, step283265⟩, True.intro⟩, True.intro⟩, step283266⟩, step283267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121872 : Forces 13 101 11 [1,9,0,6,8,0,7,4,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step194509
  decide +kernel

theorem step66534 : Forces 13 101 10 [1,9,0,6,8,0,7,4,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step121872
  decide +kernel

theorem step66535 : Forces 13 101 10 [1,0,9,6,8,0,7,4,0,0,2,3] [] Required := by
  refine priced 10003 [(667,p 0x1964c4a0624e4c831441881cc3162882),(666,p 0x32992940f18c50e1882),(1000,p 0xa1082)] ?_
  decide +kernel

theorem step66536 : Forces 13 101 10 [1,0,0,6,8,9,7,4,0,0,2,3] [] Required := by
  refine priced 10000 [(625,p 0xcb26250312714930949489a3082),(312,p 0x194c94a038e1882),(313,p 0xc52838a1082)] ?_
  decide +kernel

theorem step66537 : Forces 13 101 10 [1,0,0,6,8,0,7,4,9,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52099062873105962882)] ?_
  decide +kernel

theorem step66538 : Forces 13 101 10 [1,0,0,6,8,0,7,4,0,9,2,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step31396 : Forces 13 101 9 [1,0,0,6,8,0,7,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step66533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66534⟩, step66535⟩, True.intro⟩, True.intro⟩, step66536⟩, True.intro⟩, True.intro⟩, step66537⟩, step66538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66539 : Forces 13 101 10 [1,0,0,6,0,8,7,4,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step283268 : Forces 13 101 13 [1,9,0,6,0,8,7,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step365786 : Forces 13 101 14 [1,9,12,6,0,8,7,4,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step365787 : Forces 13 101 14 [1,9,12,6,13,8,7,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step412579 : Forces 13 101 15 [1,9,12,6,0,8,7,4,13,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step412580 : Forces 13 101 15 [1,9,12,6,14,8,7,4,13,0,2,3] [] Required := by
  refine collision 2 5 5 9 32 ?_
  decide +kernel

theorem step412581 : Forces 13 101 15 [1,9,12,6,0,8,7,4,13,14,2,3] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step365788 : Forces 13 101 14 [1,9,12,6,0,8,7,4,13,0,2,3] [] Required := by
  refine splitGap ?_ step412579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412580⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365789 : Forces 13 101 14 [1,9,12,6,0,8,7,4,0,13,2,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step283269 : Forces 13 101 13 [1,9,12,6,0,8,7,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step365786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365787⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365788⟩, step365789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365790 : Forces 13 101 14 [1,9,0,6,12,8,7,4,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step365791 : Forces 13 101 14 [1,9,13,6,12,8,7,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step365792 : Forces 13 101 14 [1,9,0,6,12,8,7,4,13,0,2,3] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e34518828c2)] ?_
  decide +kernel

theorem step365793 : Forces 13 101 14 [1,9,0,6,12,8,7,4,0,13,2,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step283270 : Forces 13 101 13 [1,9,0,6,12,8,7,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step365790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365792⟩, step365793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365794 : Forces 13 101 14 [1,9,0,6,0,8,7,4,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step365795 : Forces 13 101 14 [1,9,13,6,0,8,7,4,12,0,2,3] [] Required := by
  refine collision 0 3 6 9 23 ?_
  decide +kernel

theorem step365796 : Forces 13 101 14 [1,9,0,6,13,8,7,4,12,0,2,3] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step365797 : Forces 13 101 14 [1,9,0,6,0,8,7,4,12,13,2,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step283271 : Forces 13 101 13 [1,9,0,6,0,8,7,4,12,0,2,3] [] Required := by
  refine splitGap ?_ step365794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365795⟩, True.intro⟩, step365796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365798 : Forces 13 101 14 [1,9,0,6,0,8,7,4,0,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step365799 : Forces 13 101 14 [1,9,13,6,0,8,7,4,0,12,2,3] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step365800 : Forces 13 101 14 [1,9,0,6,13,8,7,4,0,12,2,3] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step365801 : Forces 13 101 14 [1,9,0,6,0,8,7,4,13,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step283272 : Forces 13 101 13 [1,9,0,6,0,8,7,4,0,12,2,3] [] Required := by
  refine splitGap ?_ step365798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365799⟩, True.intro⟩, step365800⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365801⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194510 : Forces 13 101 12 [1,9,0,6,0,8,7,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283269⟩, True.intro⟩, step283270⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283271⟩, step283272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121873 : Forces 13 101 11 [1,9,0,6,0,8,7,4,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step194510
  decide +kernel

theorem step66540 : Forces 13 101 10 [1,9,0,6,0,8,7,4,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step121873
  decide +kernel

theorem step66541 : Forces 13 101 10 [1,0,9,6,0,8,7,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step66542 : Forces 13 101 10 [1,0,0,6,9,8,7,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step66543 : Forces 13 101 10 [1,0,0,6,0,8,7,4,9,0,2,3] [] Required := by
  refine priced 10000 [(256,p 0x19314918a40c51c628c4c929089a3082),(770,p 0x64c5245a903c72905922082),(1025,p 0x38a1082)] ?_
  decide +kernel

theorem step66544 : Forces 13 101 10 [1,0,0,6,0,8,7,4,0,9,2,3] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step31397 : Forces 13 101 9 [1,0,0,6,0,8,7,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step66539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66540⟩, step66541⟩, True.intro⟩, step66542⟩, True.intro⟩, True.intro⟩, True.intro⟩, step66543⟩, step66544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31398 : Forces 13 101 9 [1,0,0,6,0,0,7,4,8,0,2,3] [] Required := by
  refine priced 9998 [(278,p 0x326292314818a3934c82907962882),(555,p 0x326292314818a3934472906962882),(834,p 0x631838a1082),(555,p 0x38a1082)] ?_
  decide +kernel

theorem step31399 : Forces 13 101 9 [1,0,0,6,0,0,7,4,0,8,2,3] [] Required := by
  refine priced 40 [(2,p 0x1931281893934482905922082),(6,p 0x12948f2c529048a1082),(2,p 0x12948d2c529048a1082),(5,p 0x4a5234529448a1082),(1,p 0x12948d14a50a1082)] ?_
  decide +kernel

theorem step14231 : Forces 13 101 8 [1,0,0,6,0,0,7,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step31393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31394⟩, step31395⟩, True.intro⟩, step31396⟩, step31397⟩, True.intro⟩, True.intro⟩, step31398⟩, step31399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31400 : Forces 13 101 9 [1,0,0,6,0,0,0,4,7,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904d34472905962882),(1,p 0x3262924d13c62904922082),(1,p 0x629444f34529038e1882)] ?_
  decide +kernel

theorem step121874 : Forces 13 101 11 [1,8,0,6,0,0,0,4,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step121875 : Forces 13 101 11 [1,8,10,6,0,0,0,4,7,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134cf18a40a51852882942),(1,p 0x79a294a),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step121876 : Forces 13 101 11 [1,8,0,6,10,0,0,4,7,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step283273 : Forces 13 101 13 [1,8,0,6,0,10,0,4,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step283274 : Forces 13 101 13 [1,8,12,6,0,10,0,4,7,0,2,3] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c52099273111ca40c51852882942),(741,p 0x32629231482649cc3c62902946),(1482,p 0x739c294a)] ?_
  decide +kernel

theorem step283275 : Forces 13 101 13 [1,8,0,6,12,10,0,4,7,0,2,3] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c520b92730939441c834518828c2),(638,p 0xc98a48c520992730839439c834518828c2),(213,p 0x64c52462904c939839ca2c418820c2)] ?_
  decide +kernel

theorem step283276 : Forces 13 101 13 [1,8,0,6,0,10,12,4,7,0,2,3] [] Required := by
  refine priced 10003 [(263,p 0x64c52462902d4726414834518828c2),(790,p 0x32629231481e31482c418820c2),(1842,p 0x529418c6)] ?_
  decide +kernel

theorem step283277 : Forces 13 101 13 [1,8,0,6,0,10,0,4,7,12,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step194511 : Forces 13 101 12 [1,8,0,6,0,10,0,4,7,0,2,3] [] Required := by
  refine splitGap ?_ step283273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283274⟩, True.intro⟩, step283275⟩, True.intro⟩, step283276⟩, True.intro⟩, True.intro⟩, step283277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121877 : Forces 13 101 11 [1,8,0,6,0,10,0,4,7,0,2,3] [] Required := by
  refine advance 7 9 ?_ step194511
  decide +kernel

theorem step121878 : Forces 13 101 11 [1,8,0,6,0,0,10,4,7,0,2,3] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c9a2414834518828c2),(834,p 0x631818c6),(833,p 0x18c6)] ?_
  decide +kernel

theorem step121879 : Forces 13 101 11 [1,8,0,6,0,0,0,4,7,10,2,3] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step66545 : Forces 13 101 10 [1,8,0,6,0,0,0,4,7,0,2,3] [] Required := by
  refine splitGap ?_ step121874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121875⟩, True.intro⟩, step121876⟩, step121877⟩, step121878⟩, True.intro⟩, True.intro⟩, step121879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31401 : Forces 13 101 9 [1,8,0,6,0,0,0,4,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66545
  decide +kernel

theorem step31402 : Forces 13 101 9 [1,0,8,6,0,0,0,4,7,0,2,3] [] Required := by
  refine priced 10000 [(83,p 0x32629231482e9a2394818a3162882),(750,p 0x3262923148269a2314818a3162882),(292,p 0x3262922d482699a314814a3122082),(125,p 0x44d14a50e1882),(542,p 0x1118c60a1082)] ?_
  decide +kernel

theorem step31403 : Forces 13 101 9 [1,0,0,6,8,0,0,4,7,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x32629231482699062873105962882)] ?_
  decide +kernel

theorem step31404 : Forces 13 101 9 [1,0,0,6,0,8,0,4,7,0,2,3] [] Required := by
  refine priced 10001 [(90,p 0x32629231483261cc4c929079a3082),(541,p 0x32629231482649cc4472906962882),(420,p 0x32629231482649cc3c62905922082),(481,p 0x739c38a1082)] ?_
  decide +kernel

theorem step31405 : Forces 13 101 9 [1,0,0,6,0,0,8,4,7,0,2,3] [] Required := by
  refine priced 9998 [(278,p 0x326292314818a3934c82907962882),(555,p 0x326292314818a3934472906962882),(834,p 0x631838a1082),(555,p 0x38a1082)] ?_
  decide +kernel

theorem step31406 : Forces 13 101 9 [1,0,0,6,0,0,0,4,7,8,2,3] [] Required := by
  refine priced 18 [(1,p 0x4d34472905962882),(1,p 0x4d13c62904922082),(1,p 0x44f34529038e1882)] ?_
  decide +kernel

theorem step14232 : Forces 13 101 8 [1,0,0,6,0,0,0,4,7,0,2,3] [] Required := by
  refine splitGap ?_ step31400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31401⟩, step31402⟩, True.intro⟩, step31403⟩, step31404⟩, step31405⟩, True.intro⟩, True.intro⟩, step31406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31407 : Forces 13 101 9 [1,0,0,6,0,0,0,4,0,7,2,3] [8] Required := by
  refine priced 18 [(1,p 0x3262504d34472905962882),(1,p 0x324a504d13c62904922082),(1,p 0x264a5044f34529038e1882)] ?_
  decide +kernel

theorem step31408 : Forces 13 101 9 [1,8,0,6,0,0,0,4,0,7,2,3] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step31409 : Forces 13 101 9 [1,0,8,6,0,0,0,4,0,7,2,3] [] Required := by
  refine priced 8 [(1,p 0x192d282689e314818a3122082),(1,p 0x44d14a50a1082)] ?_
  decide +kernel

theorem step31410 : Forces 13 101 9 [1,0,0,6,8,0,0,4,0,7,2,3] [] Required := by
  refine priced 9998 [(357,p 0x1931282a89062883106962882),(714,p 0x1931282689062863105922082),(1429,p 0x3c631838a1082)] ?_
  decide +kernel

theorem step121880 : Forces 13 101 11 [1,0,0,6,0,8,0,4,0,7,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step121881 : Forces 13 101 11 [1,10,0,6,0,8,0,4,0,7,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98941320e61e31482c418820c2),(2,p 0xe738529418c6),(1,p 0x739c294a)] ?_
  decide +kernel

theorem step121882 : Forces 13 101 11 [1,0,10,6,0,8,0,4,0,7,2,3] [] Required := by
  refine priced 10001 [(769,p 0xc98941320e622314818a3122082),(385,p 0xc98941120e61e314814a3122082),(1154,p 0x41ce14a50a1082),(384,p 0x39ce14a50a1082)] ?_
  decide +kernel

theorem step121883 : Forces 13 101 11 [1,0,0,6,10,8,0,4,0,7,2,3] [] Required := by
  refine priced 10000 [(556,p 0xc98941320e61072883906962882),(555,p 0xc98941320e61072873906922082),(556,p 0x1ce70a1082),(555,p 0xa1082)] ?_
  decide +kernel

theorem step121884 : Forces 13 101 11 [1,0,0,6,0,8,10,4,0,7,2,3] [] Required := by
  refine priced 10 [(1,p 0xc98940949c4a4c4472906922082),(1,p 0x529438a1082),(1,p 0x38a1082)] ?_
  decide +kernel

theorem step121885 : Forces 13 101 11 [1,0,0,6,0,8,0,4,10,7,2,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step66546 : Forces 13 101 10 [1,0,0,6,0,8,0,4,0,7,2,3] [] Required := by
  refine splitGap ?_ step121880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121881⟩, step121882⟩, True.intro⟩, step121883⟩, True.intro⟩, step121884⟩, True.intro⟩, step121885⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31411 : Forces 13 101 9 [1,0,0,6,0,8,0,4,0,7,2,3] [] Required := by
  refine advance 9 11 ?_ step66546
  decide +kernel

theorem step31412 : Forces 13 101 9 [1,0,0,6,0,0,8,4,0,7,2,3] [] Required := by
  refine collision 6 8 9 12 12 ?_
  decide +kernel

theorem step31413 : Forces 13 101 9 [1,0,0,6,0,0,0,4,8,7,2,3] [] Required := by
  refine collision 7 9 9 12 12 ?_
  decide +kernel

theorem step14233 : Forces 13 101 8 [1,0,0,6,0,0,0,4,0,7,2,3] [] Required := by
  refine splitGap ?_ step31407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31408⟩, step31409⟩, True.intro⟩, step31410⟩, step31411⟩, step31412⟩, True.intro⟩, step31413⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14234 : Forces 13 101 8 [1,0,0,0,6,0,0,4,0,0,2,3] [7] Required := by
  refine priced 18 [(1,p 0xcb262504d320c51e5962882),(1,p 0xcb24a504d11cc51a4922082),(1,p 0xca64a5044f18c51638e1882)] ?_
  decide +kernel

theorem step66547 : Forces 13 101 10 [1,7,0,0,6,0,0,4,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step121886 : Forces 13 101 11 [1,7,9,0,6,0,0,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step121887 : Forces 13 101 11 [1,7,9,10,6,0,0,4,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step121888 : Forces 13 101 11 [1,7,9,0,6,10,0,4,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step194512 : Forces 13 101 12 [1,7,9,0,6,0,10,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step194513 : Forces 13 101 12 [1,7,9,11,6,0,10,4,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step194514 : Forces 13 101 12 [1,7,9,0,6,11,10,4,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step283278 : Forces 13 101 13 [1,7,9,0,6,0,10,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step365802 : Forces 13 101 14 [1,7,9,12,6,0,10,4,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step365803 : Forces 13 101 14 [1,7,9,12,6,13,10,4,11,0,2,3] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step365804 : Forces 13 101 14 [1,7,9,12,6,0,10,4,11,13,2,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step283279 : Forces 13 101 13 [1,7,9,12,6,0,10,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step365802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365803⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365805 : Forces 13 101 14 [1,7,9,0,6,12,10,4,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step365806 : Forces 13 101 14 [1,7,9,13,6,12,10,4,11,0,2,3] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step365807 : Forces 13 101 14 [1,7,9,0,6,12,10,4,11,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step283280 : Forces 13 101 13 [1,7,9,0,6,12,10,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step365805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step365806⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283281 : Forces 13 101 13 [1,7,9,0,6,0,10,4,11,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step194515 : Forces 13 101 12 [1,7,9,0,6,0,10,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step283278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283279⟩, True.intro⟩, step283280⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194516 : Forces 13 101 12 [1,7,9,0,6,0,10,4,0,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step121889 : Forces 13 101 11 [1,7,9,0,6,0,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step194513⟩, True.intro⟩, step194514⟩, True.intro⟩, True.intro⟩, step194515⟩, step194516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194517 : Forces 13 101 12 [1,7,9,0,6,0,0,4,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step194518 : Forces 13 101 12 [1,7,9,11,6,0,0,4,10,0,2,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step194519 : Forces 13 101 12 [1,7,9,0,6,11,0,4,10,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step283282 : Forces 13 101 13 [1,7,9,0,6,0,11,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step365808 : Forces 13 101 14 [1,7,9,12,6,0,11,4,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step365809 : Forces 13 101 14 [1,7,9,12,6,13,11,4,10,0,2,3] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step365810 : Forces 13 101 14 [1,7,9,12,6,0,11,4,10,13,2,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step283283 : Forces 13 101 13 [1,7,9,12,6,0,11,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step365808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365809⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365811 : Forces 13 101 14 [1,7,9,0,6,12,11,4,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step365812 : Forces 13 101 14 [1,7,9,13,6,12,11,4,10,0,2,3] [] Required := by
  refine collision 1 4 4 7 29 ?_
  decide +kernel

theorem step365813 : Forces 13 101 14 [1,7,9,0,6,12,11,4,10,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step283284 : Forces 13 101 13 [1,7,9,0,6,12,11,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step365811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step365812⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283285 : Forces 13 101 13 [1,7,9,0,6,0,11,4,10,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step194520 : Forces 13 101 12 [1,7,9,0,6,0,11,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step283282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283283⟩, True.intro⟩, step283284⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194521 : Forces 13 101 12 [1,7,9,0,6,0,0,4,10,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step121890 : Forces 13 101 11 [1,7,9,0,6,0,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step194517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step194518⟩, True.intro⟩, step194519⟩, step194520⟩, True.intro⟩, True.intro⟩, step194521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121891 : Forces 13 101 11 [1,7,9,0,6,0,0,4,0,10,2,3] [] Required := by
  refine priced 10002 [(667,p 0xc98941344831468a41852082902),(1333,p 0x99294113463142908),(1333,p 0x1294913463142108)] ?_
  decide +kernel

theorem step66548 : Forces 13 101 10 [1,7,9,0,6,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121887⟩, True.intro⟩, step121888⟩, step121889⟩, True.intro⟩, step121890⟩, step121891⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
