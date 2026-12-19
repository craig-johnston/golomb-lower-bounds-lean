import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step87043 : Forces 13 101 10 [1,7,0,4,6,0,0,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x6596534c831439882c518828c2),(1,p 0x6594d3447314318824418820c2),(1,p 0x329a689e318a1c318818c2)] ?_
  decide +kernel

theorem step87044 : Forces 13 101 10 [1,7,9,4,6,0,0,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x6596534c83143988),(1,p 0x6594d34473143188),(1,p 0x329a689e318a)] ?_
  decide +kernel

theorem step226750 : Forces 13 101 12 [1,7,0,4,6,9,0,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step226751 : Forces 13 101 12 [1,7,11,4,6,9,0,0,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step226752 : Forces 13 101 12 [1,7,0,4,6,9,11,0,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xcb2a928388418420a34518828c2),(3,p 0xaa64210)] ?_
  decide +kernel

theorem step319753 : Forces 13 101 13 [1,7,0,4,6,9,0,11,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step319754 : Forces 13 101 13 [1,7,12,4,6,9,0,11,0,0,3,2] [] Required := by
  refine collision 1 3 3 6 19 ?_
  decide +kernel

theorem step388300 : Forces 13 101 14 [1,7,0,4,6,9,12,11,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step388301 : Forces 13 101 14 [1,7,13,4,6,9,12,11,0,0,3,2] [] Required := by
  refine collision 2 5 6 8 23 ?_
  decide +kernel

theorem step388302 : Forces 13 101 14 [1,7,0,4,6,9,12,11,13,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x64c524629034618830c2),(2500,p 0x5294)] ?_
  decide +kernel

theorem step424923 : Forces 13 101 15 [1,7,0,4,6,9,12,11,0,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step424924 : Forces 13 101 15 [1,7,14,4,6,9,12,11,0,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step424925 : Forces 13 101 15 [1,7,0,4,6,9,12,11,14,13,3,2] [] Required := by
  refine collision 5 8 8 12 32 ?_
  decide +kernel

theorem step388303 : Forces 13 101 14 [1,7,0,4,6,9,12,11,0,13,3,2] [] Required := by
  refine splitGap ?_ step424923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424924⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424925⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319755 : Forces 13 101 13 [1,7,0,4,6,9,12,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step388300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388301⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388302⟩, step388303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319756 : Forces 13 101 13 [1,7,0,4,6,9,0,11,12,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520992730839441c834618830c2),(454,p 0xc98a48c520990730839439c834518828c2),(1818,p 0xa52839ce)] ?_
  decide +kernel

theorem step319757 : Forces 13 101 13 [1,7,0,4,6,9,0,11,0,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step226753 : Forces 13 101 12 [1,7,0,4,6,9,0,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step319753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319754⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319755⟩, True.intro⟩, step319756⟩, step319757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319758 : Forces 13 101 13 [1,7,0,4,6,9,0,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step319759 : Forces 13 101 13 [1,7,12,4,6,9,0,0,11,0,3,2] [] Required := by
  refine collision 1 3 3 6 19 ?_
  decide +kernel

theorem step388304 : Forces 13 101 14 [1,7,0,4,6,9,12,0,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step388305 : Forces 13 101 14 [1,7,13,4,6,9,12,0,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step424926 : Forces 13 101 15 [1,7,0,4,6,9,12,13,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step424927 : Forces 13 101 15 [1,7,14,4,6,9,12,13,11,0,3,2] [] Required := by
  refine collision 2 5 7 9 24 ?_
  decide +kernel

theorem step424928 : Forces 13 101 15 [1,7,0,4,6,9,12,13,11,14,3,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step388306 : Forces 13 101 14 [1,7,0,4,6,9,12,13,11,0,3,2] [] Required := by
  refine splitGap ?_ step424926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388307 : Forces 13 101 14 [1,7,0,4,6,9,12,0,11,13,3,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step319760 : Forces 13 101 13 [1,7,0,4,6,9,12,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step388304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388306⟩, True.intro⟩, step388307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388308 : Forces 13 101 14 [1,7,0,4,6,9,0,12,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step388309 : Forces 13 101 14 [1,7,13,4,6,9,0,12,11,0,3,2] [] Required := by
  refine collision 2 5 7 9 23 ?_
  decide +kernel

theorem step424929 : Forces 13 101 15 [1,7,0,4,6,9,13,12,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step424930 : Forces 13 101 15 [1,7,14,4,6,9,13,12,11,0,3,2] [] Required := by
  refine collision 1 4 6 8 25 ?_
  decide +kernel

theorem step424931 : Forces 13 101 15 [1,7,0,4,6,9,13,12,11,14,3,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step388310 : Forces 13 101 14 [1,7,0,4,6,9,13,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step424929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424930⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388311 : Forces 13 101 14 [1,7,0,4,6,9,0,12,11,13,3,2] [] Required := by
  refine priced 10 [(1,p 0x990730839439c834518828c2)] ?_
  decide +kernel

theorem step319761 : Forces 13 101 13 [1,7,0,4,6,9,0,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step388308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388309⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388310⟩, True.intro⟩, True.intro⟩, step388311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319762 : Forces 13 101 13 [1,7,0,4,6,9,0,0,11,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step226754 : Forces 13 101 12 [1,7,0,4,6,9,0,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step319758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319759⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319760⟩, step319761⟩, True.intro⟩, step319762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226755 : Forces 13 101 12 [1,7,0,4,6,9,0,0,0,11,3,2] [] Required := by
  refine priced 10 [(1,p 0xca6890730739439c834518828c2),(4,p 0x9a239ce)] ?_
  decide +kernel

theorem step148788 : Forces 13 101 11 [1,7,0,4,6,9,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step226750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226751⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226752⟩, step226753⟩, step226754⟩, step226755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87045 : Forces 13 101 10 [1,7,0,4,6,9,0,0,0,0,3,2] [] Required := by
  refine advance 3 5 ?_ step148788
  decide +kernel

theorem step226756 : Forces 13 101 12 [1,7,0,4,6,0,9,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step226757 : Forces 13 101 12 [1,7,11,4,6,0,9,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step319763 : Forces 13 101 13 [1,7,0,4,6,11,9,0,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step319764 : Forces 13 101 13 [1,7,12,4,6,11,9,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step319765 : Forces 13 101 13 [1,7,0,4,6,11,9,12,0,0,3,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step388312 : Forces 13 101 14 [1,7,0,4,6,11,9,0,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step388313 : Forces 13 101 14 [1,7,13,4,6,11,9,0,12,0,3,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step424932 : Forces 13 101 15 [1,7,0,4,6,11,9,13,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step424933 : Forces 13 101 15 [1,7,14,4,6,11,9,13,12,0,3,2] [] Required := by
  refine collision 1 4 7 9 25 ?_
  decide +kernel

theorem step424934 : Forces 13 101 15 [1,7,0,4,6,11,9,13,12,14,3,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step388314 : Forces 13 101 14 [1,7,0,4,6,11,9,13,12,0,3,2] [] Required := by
  refine splitGap ?_ step424932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388315 : Forces 13 101 14 [1,7,0,4,6,11,9,0,12,13,3,2] [] Required := by
  refine collision 3 7 8 12 30 ?_
  decide +kernel

theorem step319766 : Forces 13 101 13 [1,7,0,4,6,11,9,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step388312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388313⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388314⟩, True.intro⟩, step388315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319767 : Forces 13 101 13 [1,7,0,4,6,11,9,0,0,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step226758 : Forces 13 101 12 [1,7,0,4,6,11,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step319763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319765⟩, step319766⟩, step319767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319768 : Forces 13 101 13 [1,7,0,4,6,0,9,11,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step319769 : Forces 13 101 13 [1,7,12,4,6,0,9,11,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step388316 : Forces 13 101 14 [1,7,0,4,6,12,9,11,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step388317 : Forces 13 101 14 [1,7,13,4,6,12,9,11,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step424935 : Forces 13 101 15 [1,7,0,4,6,12,9,11,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step424936 : Forces 13 101 15 [1,7,14,4,6,12,9,11,13,0,3,2] [] Required := by
  refine collision 2 5 7 9 24 ?_
  decide +kernel

theorem step424937 : Forces 13 101 15 [1,7,0,4,6,12,9,11,13,14,3,2] [] Required := by
  refine collision 5 8 8 12 32 ?_
  decide +kernel

theorem step388318 : Forces 13 101 14 [1,7,0,4,6,12,9,11,13,0,3,2] [] Required := by
  refine splitGap ?_ step424935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424936⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388319 : Forces 13 101 14 [1,7,0,4,6,12,9,11,0,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step319770 : Forces 13 101 13 [1,7,0,4,6,12,9,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step388316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388317⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388318⟩, step388319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388320 : Forces 13 101 14 [1,7,0,4,6,0,9,11,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step388321 : Forces 13 101 14 [1,7,13,4,6,0,9,11,12,0,3,2] [] Required := by
  refine collision 2 5 7 9 23 ?_
  decide +kernel

theorem step388322 : Forces 13 101 14 [1,7,0,4,6,13,9,11,12,0,3,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step424938 : Forces 13 101 15 [1,7,0,4,6,0,9,11,12,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step424939 : Forces 13 101 15 [1,7,14,4,6,0,9,11,12,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step424940 : Forces 13 101 15 [1,7,0,4,6,14,9,11,12,13,3,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step388323 : Forces 13 101 14 [1,7,0,4,6,0,9,11,12,13,3,2] [] Required := by
  refine splitGap ?_ step424938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424939⟩, True.intro⟩, True.intro⟩, step424940⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319771 : Forces 13 101 13 [1,7,0,4,6,0,9,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step388320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388321⟩, True.intro⟩, True.intro⟩, step388322⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388324 : Forces 13 101 14 [1,7,0,4,6,0,9,11,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step388325 : Forces 13 101 14 [1,7,13,4,6,0,9,11,0,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step424941 : Forces 13 101 15 [1,7,0,4,6,13,9,11,0,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step424942 : Forces 13 101 15 [1,7,14,4,6,13,9,11,0,12,3,2] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step448444 : Forces 13 101 17 [1,7,0,4,6,13,9,11,14,12,3,2] [16] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step448445 : Forces 13 101 17 [1,7,16,4,6,13,9,11,14,12,3,2] [] Required := by
  refine collision 2 5 8 10 26 ?_
  decide +kernel

theorem step441758 : Forces 13 101 16 [1,7,0,4,6,13,9,11,14,12,3,2] [] Required := by
  refine splitGap ?_ step448444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448445⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424943 : Forces 13 101 15 [1,7,0,4,6,13,9,11,14,12,3,2] [] Required := by
  refine advance 9 11 ?_ step441758
  decide +kernel

theorem step388326 : Forces 13 101 14 [1,7,0,4,6,13,9,11,0,12,3,2] [] Required := by
  refine splitGap ?_ step424941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424942⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424943⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424944 : Forces 13 101 15 [1,7,0,4,6,0,9,11,13,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step424945 : Forces 13 101 15 [1,7,14,4,6,0,9,11,13,12,3,2] [] Required := by
  refine collision 1 4 8 10 25 ?_
  decide +kernel

theorem step424946 : Forces 13 101 15 [1,7,0,4,6,14,9,11,13,12,3,2] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step388327 : Forces 13 101 14 [1,7,0,4,6,0,9,11,13,12,3,2] [] Required := by
  refine splitGap ?_ step424944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424945⟩, True.intro⟩, True.intro⟩, step424946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319772 : Forces 13 101 13 [1,7,0,4,6,0,9,11,0,12,3,2] [] Required := by
  refine splitGap ?_ step388324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388325⟩, True.intro⟩, True.intro⟩, step388326⟩, True.intro⟩, True.intro⟩, step388327⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226759 : Forces 13 101 12 [1,7,0,4,6,0,9,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step319768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319769⟩, True.intro⟩, True.intro⟩, step319770⟩, True.intro⟩, True.intro⟩, step319771⟩, step319772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319773 : Forces 13 101 13 [1,7,0,4,6,0,9,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step319774 : Forces 13 101 13 [1,7,12,4,6,0,9,0,11,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step388328 : Forces 13 101 14 [1,7,0,4,6,12,9,0,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step388329 : Forces 13 101 14 [1,7,13,4,6,12,9,0,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step388330 : Forces 13 101 14 [1,7,0,4,6,12,9,13,11,0,3,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step388331 : Forces 13 101 14 [1,7,0,4,6,12,9,0,11,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step319775 : Forces 13 101 13 [1,7,0,4,6,12,9,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step388328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388329⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388330⟩, True.intro⟩, step388331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388332 : Forces 13 101 14 [1,7,0,4,6,0,9,12,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step388333 : Forces 13 101 14 [1,7,13,4,6,0,9,12,11,0,3,2] [] Required := by
  refine collision 2 5 7 9 23 ?_
  decide +kernel

theorem step388334 : Forces 13 101 14 [1,7,0,4,6,13,9,12,11,0,3,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step424947 : Forces 13 101 15 [1,7,0,4,6,0,9,12,11,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step424948 : Forces 13 101 15 [1,7,14,4,6,0,9,12,11,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step424949 : Forces 13 101 15 [1,7,0,4,6,14,9,12,11,13,3,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step388335 : Forces 13 101 14 [1,7,0,4,6,0,9,12,11,13,3,2] [] Required := by
  refine splitGap ?_ step424947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424948⟩, True.intro⟩, True.intro⟩, step424949⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319776 : Forces 13 101 13 [1,7,0,4,6,0,9,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step388332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388333⟩, True.intro⟩, True.intro⟩, step388334⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388336 : Forces 13 101 14 [1,7,0,4,6,0,9,0,11,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step388337 : Forces 13 101 14 [1,7,13,4,6,0,9,0,11,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step388338 : Forces 13 101 14 [1,7,0,4,6,13,9,0,11,12,3,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step424950 : Forces 13 101 15 [1,7,0,4,6,0,9,13,11,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step424951 : Forces 13 101 15 [1,7,14,4,6,0,9,13,11,12,3,2] [] Required := by
  refine collision 0 4 8 11 26 ?_
  decide +kernel

theorem step424952 : Forces 13 101 15 [1,7,0,4,6,14,9,13,11,12,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step388339 : Forces 13 101 14 [1,7,0,4,6,0,9,13,11,12,3,2] [] Required := by
  refine splitGap ?_ step424950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424951⟩, True.intro⟩, True.intro⟩, step424952⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319777 : Forces 13 101 13 [1,7,0,4,6,0,9,0,11,12,3,2] [] Required := by
  refine splitGap ?_ step388336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388337⟩, True.intro⟩, True.intro⟩, step388338⟩, True.intro⟩, step388339⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226760 : Forces 13 101 12 [1,7,0,4,6,0,9,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step319773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319774⟩, True.intro⟩, True.intro⟩, step319775⟩, True.intro⟩, step319776⟩, True.intro⟩, step319777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319778 : Forces 13 101 13 [1,7,0,4,6,0,9,0,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step319779 : Forces 13 101 13 [1,7,12,4,6,0,9,0,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step319780 : Forces 13 101 13 [1,7,0,4,6,12,9,0,0,11,3,2] [] Required := by
  refine priced 9 [(1,p 0x194c941c420c2c518828c2),(3,p 0x264210)] ?_
  decide +kernel

theorem step388340 : Forces 13 101 14 [1,7,0,4,6,0,9,12,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step388341 : Forces 13 101 14 [1,7,13,4,6,0,9,12,0,11,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step441759 : Forces 13 101 16 [1,7,0,4,6,13,9,12,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441760 : Forces 13 101 16 [1,7,15,4,6,13,9,12,0,11,3,2] [] Required := by
  refine collision 1 3 5 7 22 ?_
  decide +kernel

theorem step450329 : Forces 13 101 18 [1,7,0,4,6,13,9,12,15,11,3,2] [17] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step450330 : Forces 13 101 18 [1,7,17,4,6,13,9,12,15,11,3,2] [] Required := by
  refine collision 0 4 8 11 29 ?_
  decide +kernel

theorem step448446 : Forces 13 101 17 [1,7,0,4,6,13,9,12,15,11,3,2] [] Required := by
  refine splitGap ?_ step450329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450330⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441761 : Forces 13 101 16 [1,7,0,4,6,13,9,12,15,11,3,2] [] Required := by
  refine advance 9 12 ?_ step448446
  decide +kernel

theorem step424953 : Forces 13 101 15 [1,7,0,4,6,13,9,12,0,11,3,2] [] Required := by
  refine splitGap ?_ step441759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441761⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388342 : Forces 13 101 14 [1,7,0,4,6,13,9,12,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step424953
  decide +kernel

theorem step441762 : Forces 13 101 16 [1,7,0,4,6,0,9,12,13,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step441763 : Forces 13 101 16 [1,7,15,4,6,0,9,12,13,11,3,2] [] Required := by
  refine collision 0 4 8 11 27 ?_
  decide +kernel

theorem step441764 : Forces 13 101 16 [1,7,0,4,6,15,9,12,13,11,3,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step424954 : Forces 13 101 15 [1,7,0,4,6,0,9,12,13,11,3,2] [] Required := by
  refine splitGap ?_ step441762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441763⟩, True.intro⟩, True.intro⟩, step441764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388343 : Forces 13 101 14 [1,7,0,4,6,0,9,12,13,11,3,2] [] Required := by
  refine advance 9 11 ?_ step424954
  decide +kernel

theorem step319781 : Forces 13 101 13 [1,7,0,4,6,0,9,12,0,11,3,2] [] Required := by
  refine splitGap ?_ step388340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388341⟩, True.intro⟩, True.intro⟩, step388342⟩, True.intro⟩, True.intro⟩, step388343⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388344 : Forces 13 101 14 [1,7,0,4,6,0,9,0,12,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step388345 : Forces 13 101 14 [1,7,13,4,6,0,9,0,12,11,3,2] [] Required := by
  refine collision 2 5 8 10 23 ?_
  decide +kernel

theorem step388346 : Forces 13 101 14 [1,7,0,4,6,13,9,0,12,11,3,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step441765 : Forces 13 101 16 [1,7,0,4,6,0,9,13,12,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step441766 : Forces 13 101 16 [1,7,15,4,6,0,9,13,12,11,3,2] [] Required := by
  refine collision 1 4 8 11 26 ?_
  decide +kernel

theorem step441767 : Forces 13 101 16 [1,7,0,4,6,15,9,13,12,11,3,2] [] Required := by
  refine collision 3 6 7 9 25 ?_
  decide +kernel

theorem step424955 : Forces 13 101 15 [1,7,0,4,6,0,9,13,12,11,3,2] [] Required := by
  refine splitGap ?_ step441765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441766⟩, True.intro⟩, True.intro⟩, step441767⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388347 : Forces 13 101 14 [1,7,0,4,6,0,9,13,12,11,3,2] [] Required := by
  refine advance 9 11 ?_ step424955
  decide +kernel

theorem step319782 : Forces 13 101 13 [1,7,0,4,6,0,9,0,12,11,3,2] [] Required := by
  refine splitGap ?_ step388344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388345⟩, True.intro⟩, True.intro⟩, step388346⟩, True.intro⟩, step388347⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226761 : Forces 13 101 12 [1,7,0,4,6,0,9,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step319778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319779⟩, True.intro⟩, True.intro⟩, step319780⟩, True.intro⟩, step319781⟩, step319782⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148789 : Forces 13 101 11 [1,7,0,4,6,0,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step226756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226757⟩, True.intro⟩, True.intro⟩, step226758⟩, True.intro⟩, step226759⟩, step226760⟩, step226761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87046 : Forces 13 101 10 [1,7,0,4,6,0,9,0,0,0,3,2] [] Required := by
  refine advance 3 5 ?_ step148789
  decide +kernel

theorem step226762 : Forces 13 101 12 [1,7,0,4,6,0,0,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step226763 : Forces 13 101 12 [1,7,11,4,6,0,0,9,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step319783 : Forces 13 101 13 [1,7,0,4,6,11,0,9,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step319784 : Forces 13 101 13 [1,7,12,4,6,11,0,9,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step319785 : Forces 13 101 13 [1,7,0,4,6,11,12,9,0,0,3,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step319786 : Forces 13 101 13 [1,7,0,4,6,11,0,9,12,0,3,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step319787 : Forces 13 101 13 [1,7,0,4,6,11,0,9,0,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step226764 : Forces 13 101 12 [1,7,0,4,6,11,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step319783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319784⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319785⟩, True.intro⟩, step319786⟩, step319787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319788 : Forces 13 101 13 [1,7,0,4,6,0,11,9,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step319789 : Forces 13 101 13 [1,7,12,4,6,0,11,9,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step388348 : Forces 13 101 14 [1,7,0,4,6,12,11,9,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step388349 : Forces 13 101 14 [1,7,13,4,6,12,11,9,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step388350 : Forces 13 101 14 [1,7,0,4,6,12,11,9,13,0,3,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step388351 : Forces 13 101 14 [1,7,0,4,6,12,11,9,0,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step319790 : Forces 13 101 13 [1,7,0,4,6,12,11,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step388348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388350⟩, step388351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388352 : Forces 13 101 14 [1,7,0,4,6,0,11,9,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step388353 : Forces 13 101 14 [1,7,13,4,6,0,11,9,12,0,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step424956 : Forces 13 101 15 [1,7,0,4,6,13,11,9,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step424957 : Forces 13 101 15 [1,7,14,4,6,13,11,9,12,0,3,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step424958 : Forces 13 101 15 [1,7,0,4,6,13,11,9,12,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step388354 : Forces 13 101 14 [1,7,0,4,6,13,11,9,12,0,3,2] [] Required := by
  refine splitGap ?_ step424956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424957⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424959 : Forces 13 101 15 [1,7,0,4,6,0,11,9,12,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step424960 : Forces 13 101 15 [1,7,14,4,6,0,11,9,12,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step424961 : Forces 13 101 15 [1,7,0,4,6,14,11,9,12,13,3,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step388355 : Forces 13 101 14 [1,7,0,4,6,0,11,9,12,13,3,2] [] Required := by
  refine splitGap ?_ step424959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424960⟩, True.intro⟩, True.intro⟩, step424961⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319791 : Forces 13 101 13 [1,7,0,4,6,0,11,9,12,0,3,2] [] Required := by
  refine splitGap ?_ step388352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388353⟩, True.intro⟩, True.intro⟩, step388354⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388356 : Forces 13 101 14 [1,7,0,4,6,0,11,9,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step388357 : Forces 13 101 14 [1,7,13,4,6,0,11,9,0,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step424962 : Forces 13 101 15 [1,7,0,4,6,13,11,9,0,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step424963 : Forces 13 101 15 [1,7,14,4,6,13,11,9,0,12,3,2] [] Required := by
  refine collision 2 5 5 7 24 ?_
  decide +kernel

theorem step424964 : Forces 13 101 15 [1,7,0,4,6,13,11,9,14,12,3,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step388358 : Forces 13 101 14 [1,7,0,4,6,13,11,9,0,12,3,2] [] Required := by
  refine splitGap ?_ step424962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424963⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424964⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424965 : Forces 13 101 15 [1,7,0,4,6,0,11,9,13,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step424966 : Forces 13 101 15 [1,7,14,4,6,0,11,9,13,12,3,2] [] Required := by
  refine collision 1 4 8 10 25 ?_
  decide +kernel

theorem step424967 : Forces 13 101 15 [1,7,0,4,6,14,11,9,13,12,3,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step388359 : Forces 13 101 14 [1,7,0,4,6,0,11,9,13,12,3,2] [] Required := by
  refine splitGap ?_ step424965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424966⟩, True.intro⟩, True.intro⟩, step424967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319792 : Forces 13 101 13 [1,7,0,4,6,0,11,9,0,12,3,2] [] Required := by
  refine splitGap ?_ step388356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388357⟩, True.intro⟩, True.intro⟩, step388358⟩, True.intro⟩, True.intro⟩, step388359⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226765 : Forces 13 101 12 [1,7,0,4,6,0,11,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step319788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319789⟩, True.intro⟩, True.intro⟩, step319790⟩, True.intro⟩, True.intro⟩, step319791⟩, step319792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319793 : Forces 13 101 13 [1,7,0,4,6,0,0,9,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step319794 : Forces 13 101 13 [1,7,12,4,6,0,0,9,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step388360 : Forces 13 101 14 [1,7,0,4,6,12,0,9,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step388361 : Forces 13 101 14 [1,7,13,4,6,12,0,9,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step388362 : Forces 13 101 14 [1,7,0,4,6,12,13,9,11,0,3,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step388363 : Forces 13 101 14 [1,7,0,4,6,12,0,9,11,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step319795 : Forces 13 101 13 [1,7,0,4,6,12,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step388360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388361⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388362⟩, True.intro⟩, True.intro⟩, step388363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388364 : Forces 13 101 14 [1,7,0,4,6,0,12,9,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step388365 : Forces 13 101 14 [1,7,13,4,6,0,12,9,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step424968 : Forces 13 101 15 [1,7,0,4,6,13,12,9,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step424969 : Forces 13 101 15 [1,7,14,4,6,13,12,9,11,0,3,2] [] Required := by
  refine collision 0 5 6 9 32 ?_
  decide +kernel

theorem step424970 : Forces 13 101 15 [1,7,0,4,6,13,12,9,11,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step388366 : Forces 13 101 14 [1,7,0,4,6,13,12,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step424968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424969⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424971 : Forces 13 101 15 [1,7,0,4,6,0,12,9,11,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step424972 : Forces 13 101 15 [1,7,14,4,6,0,12,9,11,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step424973 : Forces 13 101 15 [1,7,0,4,6,14,12,9,11,13,3,2] [] Required := by
  refine collision 3 6 8 10 24 ?_
  decide +kernel

theorem step388367 : Forces 13 101 14 [1,7,0,4,6,0,12,9,11,13,3,2] [] Required := by
  refine splitGap ?_ step424971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424972⟩, True.intro⟩, True.intro⟩, step424973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319796 : Forces 13 101 13 [1,7,0,4,6,0,12,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step388364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388365⟩, True.intro⟩, True.intro⟩, step388366⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319797 : Forces 13 101 13 [1,7,0,4,6,0,0,9,11,12,3,2] [] Required := by
  refine priced 9 [(1,p 0x1344731439882c518828c2),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step226766 : Forces 13 101 12 [1,7,0,4,6,0,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step319793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319794⟩, True.intro⟩, True.intro⟩, step319795⟩, step319796⟩, True.intro⟩, True.intro⟩, step319797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319798 : Forces 13 101 13 [1,7,0,4,6,0,0,9,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step319799 : Forces 13 101 13 [1,7,12,4,6,0,0,9,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step319800 : Forces 13 101 13 [1,7,0,4,6,12,0,9,0,11,3,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0990730839439c834518828c2),(1,p 0x94a439ce)] ?_
  decide +kernel

theorem step388368 : Forces 13 101 14 [1,7,0,4,6,0,12,9,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step388369 : Forces 13 101 14 [1,7,13,4,6,0,12,9,0,11,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step441768 : Forces 13 101 16 [1,7,0,4,6,13,12,9,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441769 : Forces 13 101 16 [1,7,15,4,6,13,12,9,0,11,3,2] [] Required := by
  refine collision 2 5 5 7 25 ?_
  decide +kernel

theorem step441770 : Forces 13 101 16 [1,7,0,4,6,13,12,9,15,11,3,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step424974 : Forces 13 101 15 [1,7,0,4,6,13,12,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step441768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441770⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388370 : Forces 13 101 14 [1,7,0,4,6,13,12,9,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step424974
  decide +kernel

theorem step388371 : Forces 13 101 14 [1,7,0,4,6,0,12,9,13,11,3,2] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step319801 : Forces 13 101 13 [1,7,0,4,6,0,12,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step388368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388369⟩, True.intro⟩, True.intro⟩, step388370⟩, True.intro⟩, True.intro⟩, step388371⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319802 : Forces 13 101 13 [1,7,0,4,6,0,0,9,12,11,3,2] [] Required := by
  refine priced 9 [(1,p 0x1344731439882c518828c2),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step226767 : Forces 13 101 12 [1,7,0,4,6,0,0,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step319798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319799⟩, True.intro⟩, True.intro⟩, step319800⟩, step319801⟩, True.intro⟩, step319802⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148790 : Forces 13 101 11 [1,7,0,4,6,0,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step226762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226763⟩, True.intro⟩, True.intro⟩, step226764⟩, step226765⟩, True.intro⟩, step226766⟩, step226767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87047 : Forces 13 101 10 [1,7,0,4,6,0,0,9,0,0,3,2] [] Required := by
  refine advance 3 5 ?_ step148790
  decide +kernel

theorem step226768 : Forces 13 101 12 [1,7,0,4,6,0,0,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step226769 : Forces 13 101 12 [1,7,11,4,6,0,0,0,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step319803 : Forces 13 101 13 [1,7,0,4,6,11,0,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step319804 : Forces 13 101 13 [1,7,12,4,6,11,0,0,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step388372 : Forces 13 101 14 [1,7,0,4,6,11,12,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step388373 : Forces 13 101 14 [1,7,13,4,6,11,12,0,9,0,3,2] [] Required := by
  refine collision 2 5 5 7 23 ?_
  decide +kernel

theorem step424975 : Forces 13 101 15 [1,7,0,4,6,11,12,13,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step424976 : Forces 13 101 15 [1,7,14,4,6,11,12,13,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step424977 : Forces 13 101 15 [1,7,0,4,6,11,12,13,9,14,3,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step388374 : Forces 13 101 14 [1,7,0,4,6,11,12,13,9,0,3,2] [] Required := by
  refine splitGap ?_ step424975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424978 : Forces 13 101 15 [1,7,0,4,6,11,12,0,9,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step424979 : Forces 13 101 15 [1,7,14,4,6,11,12,0,9,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step424980 : Forces 13 101 15 [1,7,0,4,6,11,12,14,9,13,3,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step388375 : Forces 13 101 14 [1,7,0,4,6,11,12,0,9,13,3,2] [] Required := by
  refine splitGap ?_ step424978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424980⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319805 : Forces 13 101 13 [1,7,0,4,6,11,12,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step388372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388373⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388374⟩, True.intro⟩, step388375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319806 : Forces 13 101 13 [1,7,0,4,6,11,0,12,9,0,3,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step319807 : Forces 13 101 13 [1,7,0,4,6,11,0,0,9,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step226770 : Forces 13 101 12 [1,7,0,4,6,11,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step319803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319804⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319805⟩, step319806⟩, True.intro⟩, step319807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319808 : Forces 13 101 13 [1,7,0,4,6,0,11,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step319809 : Forces 13 101 13 [1,7,12,4,6,0,11,0,9,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step388376 : Forces 13 101 14 [1,7,0,4,6,12,11,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step388377 : Forces 13 101 14 [1,7,13,4,6,12,11,0,9,0,3,2] [] Required := by
  refine collision 2 5 5 7 23 ?_
  decide +kernel

theorem step388378 : Forces 13 101 14 [1,7,0,4,6,12,11,13,9,0,3,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step388379 : Forces 13 101 14 [1,7,0,4,6,12,11,0,9,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step319810 : Forces 13 101 13 [1,7,0,4,6,12,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step388376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388377⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388378⟩, True.intro⟩, step388379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388380 : Forces 13 101 14 [1,7,0,4,6,0,11,12,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step388381 : Forces 13 101 14 [1,7,13,4,6,0,11,12,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step388382 : Forces 13 101 14 [1,7,0,4,6,13,11,12,9,0,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step424981 : Forces 13 101 15 [1,7,0,4,6,0,11,12,9,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step424982 : Forces 13 101 15 [1,7,14,4,6,0,11,12,9,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step424983 : Forces 13 101 15 [1,7,0,4,6,14,11,12,9,13,3,2] [] Required := by
  refine collision 5 7 8 11 25 ?_
  decide +kernel

theorem step388383 : Forces 13 101 14 [1,7,0,4,6,0,11,12,9,13,3,2] [] Required := by
  refine splitGap ?_ step424981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424982⟩, True.intro⟩, True.intro⟩, step424983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319811 : Forces 13 101 13 [1,7,0,4,6,0,11,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step388380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388381⟩, True.intro⟩, True.intro⟩, step388382⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388384 : Forces 13 101 14 [1,7,0,4,6,0,11,0,9,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step388385 : Forces 13 101 14 [1,7,13,4,6,0,11,0,9,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step388386 : Forces 13 101 14 [1,7,0,4,6,13,11,0,9,12,3,2] [] Required := by
  refine collision 5 7 8 11 24 ?_
  decide +kernel

theorem step388387 : Forces 13 101 14 [1,7,0,4,6,0,11,13,9,12,3,2] [] Required := by
  refine collision 6 8 8 11 24 ?_
  decide +kernel

theorem step319812 : Forces 13 101 13 [1,7,0,4,6,0,11,0,9,12,3,2] [] Required := by
  refine splitGap ?_ step388384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388385⟩, True.intro⟩, True.intro⟩, step388386⟩, True.intro⟩, step388387⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226771 : Forces 13 101 12 [1,7,0,4,6,0,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step319808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319809⟩, True.intro⟩, True.intro⟩, step319810⟩, True.intro⟩, step319811⟩, True.intro⟩, step319812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319813 : Forces 13 101 13 [1,7,0,4,6,0,0,11,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step319814 : Forces 13 101 13 [1,7,12,4,6,0,0,11,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step388388 : Forces 13 101 14 [1,7,0,4,6,12,0,11,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step388389 : Forces 13 101 14 [1,7,13,4,6,12,0,11,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step424984 : Forces 13 101 15 [1,7,0,4,6,12,13,11,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step424985 : Forces 13 101 15 [1,7,14,4,6,12,13,11,9,0,3,2] [] Required := by
  refine collision 2 5 6 8 24 ?_
  decide +kernel

theorem step441771 : Forces 13 101 16 [1,7,0,4,6,12,13,11,9,14,3,2] [15] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step441772 : Forces 13 101 16 [1,7,15,4,6,12,13,11,9,14,3,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step424986 : Forces 13 101 15 [1,7,0,4,6,12,13,11,9,14,3,2] [] Required := by
  refine splitGap ?_ step441771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441772⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388390 : Forces 13 101 14 [1,7,0,4,6,12,13,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step424984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424985⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388391 : Forces 13 101 14 [1,7,0,4,6,12,0,11,9,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step319815 : Forces 13 101 13 [1,7,0,4,6,12,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step388388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388389⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388390⟩, True.intro⟩, True.intro⟩, step388391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388392 : Forces 13 101 14 [1,7,0,4,6,0,12,11,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step388393 : Forces 13 101 14 [1,7,13,4,6,0,12,11,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step388394 : Forces 13 101 14 [1,7,0,4,6,13,12,11,9,0,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step388395 : Forces 13 101 14 [1,7,0,4,6,0,12,11,9,13,3,2] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step319816 : Forces 13 101 13 [1,7,0,4,6,0,12,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step388392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388393⟩, True.intro⟩, True.intro⟩, step388394⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319817 : Forces 13 101 13 [1,7,0,4,6,0,0,11,9,12,3,2] [] Required := by
  refine priced 10 [(1,p 0x13447314398834518828c2),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step226772 : Forces 13 101 12 [1,7,0,4,6,0,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step319813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319814⟩, True.intro⟩, True.intro⟩, step319815⟩, step319816⟩, True.intro⟩, True.intro⟩, step319817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226773 : Forces 13 101 12 [1,7,0,4,6,0,0,0,9,11,3,2] [] Required := by
  refine priced 10 [(1,p 0x653447314398834518828c2),(2,p 0x89e318c)] ?_
  decide +kernel

theorem step148791 : Forces 13 101 11 [1,7,0,4,6,0,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step226768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226769⟩, True.intro⟩, True.intro⟩, step226770⟩, step226771⟩, step226772⟩, True.intro⟩, step226773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87048 : Forces 13 101 10 [1,7,0,4,6,0,0,0,9,0,3,2] [] Required := by
  refine advance 3 5 ?_ step148791
  decide +kernel

theorem step87049 : Forces 13 101 10 [1,7,0,4,6,0,0,0,0,9,3,2] [] Required := by
  refine priced 25 [(1,p 0x195533c731431882c518828c2),(1,p 0x195533c631431882c518828c2),(1,p 0x194d13c631431882c418820c2),(6,p 0x2689e318c),(6,p 0x89e318c)] ?_
  decide +kernel

theorem step42094 : Forces 13 101 9 [1,7,0,4,6,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step87043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87044⟩, True.intro⟩, True.intro⟩, step87045⟩, step87046⟩, step87047⟩, step87048⟩, step87049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19083 : Forces 13 101 8 [1,7,0,4,6,0,0,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step42094
  decide +kernel

theorem step19084 : Forces 13 101 8 [1,0,7,4,6,0,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(161,p 0x6596594c8314418820c3162882),(162,p 0x65965544831439881cc3162882),(887,p 0x659553447314318818c3162882),(80,p 0x65345118c60e1882)] ?_
  decide +kernel

theorem step19085 : Forces 13 101 8 [1,0,0,4,6,7,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(417,p 0x65965324e610728839069a3082),(416,p 0x65965324e61072883906962882),(834,p 0x194d13c739838a1082),(416,p 0x25290a1082)] ?_
  decide +kernel

end Pure13L101
