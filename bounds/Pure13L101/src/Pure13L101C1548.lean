import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step148646 : Forces 13 101 11 [1,6,0,4,9,8,0,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step148647 : Forces 13 101 11 [1,6,10,4,9,8,0,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step226344 : Forces 13 101 12 [1,6,0,4,9,8,10,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step226345 : Forces 13 101 12 [1,6,11,4,9,8,10,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step226346 : Forces 13 101 12 [1,6,0,4,9,8,10,11,0,0,3,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step319179 : Forces 13 101 13 [1,6,0,4,9,8,10,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step319180 : Forces 13 101 13 [1,6,12,4,9,8,10,0,11,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step424790 : Forces 13 101 15 [1,6,0,4,9,8,10,12,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step424791 : Forces 13 101 15 [1,6,14,4,9,8,10,12,11,0,3,2] [] Required := by
  refine collision 1 5 6 9 33 ?_
  decide +kernel

theorem step424792 : Forces 13 101 15 [1,6,0,4,9,8,10,12,11,14,3,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step388043 : Forces 13 101 14 [1,6,0,4,9,8,10,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step424790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319181 : Forces 13 101 13 [1,6,0,4,9,8,10,12,11,0,3,2] [] Required := by
  refine advance 3 5 ?_ step388043
  decide +kernel

theorem step319182 : Forces 13 101 13 [1,6,0,4,9,8,10,0,11,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step226347 : Forces 13 101 12 [1,6,0,4,9,8,10,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step319179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319180⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319181⟩, True.intro⟩, step319182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319183 : Forces 13 101 13 [1,6,0,4,9,8,10,0,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step319184 : Forces 13 101 13 [1,6,12,4,9,8,10,0,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step441657 : Forces 13 101 16 [1,6,0,4,9,8,10,12,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441658 : Forces 13 101 16 [1,6,15,4,9,8,10,12,0,11,3,2] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step441659 : Forces 13 101 16 [1,6,0,4,9,8,10,12,15,11,3,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step424793 : Forces 13 101 15 [1,6,0,4,9,8,10,12,0,11,3,2] [] Required := by
  refine splitGap ?_ step441657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441658⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441659⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388044 : Forces 13 101 14 [1,6,0,4,9,8,10,12,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step424793
  decide +kernel

theorem step319185 : Forces 13 101 13 [1,6,0,4,9,8,10,12,0,11,3,2] [] Required := by
  refine advance 3 5 ?_ step388044
  decide +kernel

theorem step441660 : Forces 13 101 16 [1,6,0,4,9,8,10,0,12,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step441661 : Forces 13 101 16 [1,6,15,4,9,8,10,0,12,11,3,2] [] Required := by
  refine collision 2 5 8 12 28 ?_
  decide +kernel

theorem step441662 : Forces 13 101 16 [1,6,0,4,9,8,10,15,12,11,3,2] [] Required := by
  refine collision 4 7 7 9 27 ?_
  decide +kernel

theorem step424794 : Forces 13 101 15 [1,6,0,4,9,8,10,0,12,11,3,2] [] Required := by
  refine splitGap ?_ step441660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441661⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441662⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388045 : Forces 13 101 14 [1,6,0,4,9,8,10,0,12,11,3,2] [] Required := by
  refine advance 9 11 ?_ step424794
  decide +kernel

theorem step319186 : Forces 13 101 13 [1,6,0,4,9,8,10,0,12,11,3,2] [] Required := by
  refine advance 3 5 ?_ step388045
  decide +kernel

theorem step226348 : Forces 13 101 12 [1,6,0,4,9,8,10,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step319183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319184⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319185⟩, step319186⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148648 : Forces 13 101 11 [1,6,0,4,9,8,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step226344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226346⟩, step226347⟩, step226348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226349 : Forces 13 101 12 [1,6,0,4,9,8,0,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step226350 : Forces 13 101 12 [1,6,11,4,9,8,0,10,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step226351 : Forces 13 101 12 [1,6,0,4,9,8,11,10,0,0,3,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step226352 : Forces 13 101 12 [1,6,0,4,9,8,0,10,11,0,3,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step319187 : Forces 13 101 13 [1,6,0,4,9,8,0,10,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step319188 : Forces 13 101 13 [1,6,12,4,9,8,0,10,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step441663 : Forces 13 101 16 [1,6,0,4,9,8,12,10,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441664 : Forces 13 101 16 [1,6,15,4,9,8,12,10,0,11,3,2] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step441665 : Forces 13 101 16 [1,6,0,4,9,8,12,10,15,11,3,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step424795 : Forces 13 101 15 [1,6,0,4,9,8,12,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step441663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441664⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441665⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388046 : Forces 13 101 14 [1,6,0,4,9,8,12,10,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step424795
  decide +kernel

theorem step319189 : Forces 13 101 13 [1,6,0,4,9,8,12,10,0,11,3,2] [] Required := by
  refine advance 3 5 ?_ step388046
  decide +kernel

theorem step441666 : Forces 13 101 16 [1,6,0,4,9,8,0,10,12,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step441667 : Forces 13 101 16 [1,6,15,4,9,8,0,10,12,11,3,2] [] Required := by
  refine collision 2 5 8 12 28 ?_
  decide +kernel

theorem step441668 : Forces 13 101 16 [1,6,0,4,9,8,15,10,12,11,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step424796 : Forces 13 101 15 [1,6,0,4,9,8,0,10,12,11,3,2] [] Required := by
  refine splitGap ?_ step441666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441667⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441668⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388047 : Forces 13 101 14 [1,6,0,4,9,8,0,10,12,11,3,2] [] Required := by
  refine advance 9 11 ?_ step424796
  decide +kernel

theorem step319190 : Forces 13 101 13 [1,6,0,4,9,8,0,10,12,11,3,2] [] Required := by
  refine advance 3 5 ?_ step388047
  decide +kernel

theorem step226353 : Forces 13 101 12 [1,6,0,4,9,8,0,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step319187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319188⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319189⟩, True.intro⟩, step319190⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148649 : Forces 13 101 11 [1,6,0,4,9,8,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step226349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226350⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226351⟩, True.intro⟩, step226352⟩, step226353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226354 : Forces 13 101 12 [1,6,0,4,9,8,0,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step226355 : Forces 13 101 12 [1,6,11,4,9,8,0,0,10,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step319191 : Forces 13 101 13 [1,6,0,4,9,8,11,0,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step319192 : Forces 13 101 13 [1,6,12,4,9,8,11,0,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step424797 : Forces 13 101 15 [1,6,0,4,9,8,11,12,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step424798 : Forces 13 101 15 [1,6,14,4,9,8,11,12,10,0,3,2] [] Required := by
  refine collision 1 5 6 9 33 ?_
  decide +kernel

theorem step424799 : Forces 13 101 15 [1,6,0,4,9,8,11,12,10,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step388048 : Forces 13 101 14 [1,6,0,4,9,8,11,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step424797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424798⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319193 : Forces 13 101 13 [1,6,0,4,9,8,11,12,10,0,3,2] [] Required := by
  refine advance 3 5 ?_ step388048
  decide +kernel

theorem step319194 : Forces 13 101 13 [1,6,0,4,9,8,11,0,10,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step226356 : Forces 13 101 12 [1,6,0,4,9,8,11,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step319191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319193⟩, True.intro⟩, step319194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226357 : Forces 13 101 12 [1,6,0,4,9,8,0,11,10,0,3,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step226358 : Forces 13 101 12 [1,6,0,4,9,8,0,0,10,11,3,2] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step148650 : Forces 13 101 11 [1,6,0,4,9,8,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step226354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226355⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226356⟩, step226357⟩, True.intro⟩, step226358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148651 : Forces 13 101 11 [1,6,0,4,9,8,0,0,0,10,3,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step86974 : Forces 13 101 10 [1,6,0,4,9,8,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step148646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148647⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148648⟩, step148649⟩, step148650⟩, step148651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148652 : Forces 13 101 11 [1,6,0,4,0,8,9,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step148653 : Forces 13 101 11 [1,6,10,4,0,8,9,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step226359 : Forces 13 101 12 [1,6,0,4,10,8,9,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step226360 : Forces 13 101 12 [1,6,11,4,10,8,9,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step319195 : Forces 13 101 13 [1,6,0,4,10,8,9,11,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step319196 : Forces 13 101 13 [1,6,12,4,10,8,9,11,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step388049 : Forces 13 101 14 [1,6,0,4,10,8,9,11,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step388050 : Forces 13 101 14 [1,6,13,4,10,8,9,11,12,0,3,2] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step388051 : Forces 13 101 14 [1,6,0,4,10,8,9,11,12,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step319197 : Forces 13 101 13 [1,6,0,4,10,8,9,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step388049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388050⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319198 : Forces 13 101 13 [1,6,0,4,10,8,9,11,0,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step226361 : Forces 13 101 12 [1,6,0,4,10,8,9,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step319195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319196⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319197⟩, step319198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319199 : Forces 13 101 13 [1,6,0,4,10,8,9,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step319200 : Forces 13 101 13 [1,6,12,4,10,8,9,0,11,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step388052 : Forces 13 101 14 [1,6,0,4,10,8,9,12,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step388053 : Forces 13 101 14 [1,6,13,4,10,8,9,12,11,0,3,2] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step388054 : Forces 13 101 14 [1,6,0,4,10,8,9,12,11,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step319201 : Forces 13 101 13 [1,6,0,4,10,8,9,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step388052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388053⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319202 : Forces 13 101 13 [1,6,0,4,10,8,9,0,11,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step226362 : Forces 13 101 12 [1,6,0,4,10,8,9,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step319199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319200⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319201⟩, True.intro⟩, step319202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226363 : Forces 13 101 12 [1,6,0,4,10,8,9,0,0,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step148654 : Forces 13 101 11 [1,6,0,4,10,8,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step226359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226360⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226361⟩, step226362⟩, step226363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226364 : Forces 13 101 12 [1,6,0,4,0,8,9,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step226365 : Forces 13 101 12 [1,6,11,4,0,8,9,10,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step226366 : Forces 13 101 12 [1,6,0,4,11,8,9,10,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step319203 : Forces 13 101 13 [1,6,0,4,0,8,9,10,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step319204 : Forces 13 101 13 [1,6,12,4,0,8,9,10,11,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step388055 : Forces 13 101 14 [1,6,0,4,12,8,9,10,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step388056 : Forces 13 101 14 [1,6,13,4,12,8,9,10,11,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step388057 : Forces 13 101 14 [1,6,0,4,12,8,9,10,11,13,3,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step319205 : Forces 13 101 13 [1,6,0,4,12,8,9,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step388055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388056⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319206 : Forces 13 101 13 [1,6,0,4,0,8,9,10,11,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step226367 : Forces 13 101 12 [1,6,0,4,0,8,9,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step319203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319204⟩, True.intro⟩, step319205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319207 : Forces 13 101 13 [1,6,0,4,0,8,9,10,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step319208 : Forces 13 101 13 [1,6,12,4,0,8,9,10,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step319209 : Forces 13 101 13 [1,6,0,4,12,8,9,10,0,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step388058 : Forces 13 101 14 [1,6,0,4,0,8,9,10,12,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step388059 : Forces 13 101 14 [1,6,13,4,0,8,9,10,12,11,3,2] [] Required := by
  refine collision 1 4 8 10 23 ?_
  decide +kernel

theorem step388060 : Forces 13 101 14 [1,6,0,4,13,8,9,10,12,11,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step319210 : Forces 13 101 13 [1,6,0,4,0,8,9,10,12,11,3,2] [] Required := by
  refine splitGap ?_ step388058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388059⟩, True.intro⟩, step388060⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226368 : Forces 13 101 12 [1,6,0,4,0,8,9,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step319207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319208⟩, True.intro⟩, step319209⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319210⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148655 : Forces 13 101 11 [1,6,0,4,0,8,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step226364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226365⟩, True.intro⟩, step226366⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226367⟩, step226368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226369 : Forces 13 101 12 [1,6,0,4,0,8,9,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step226370 : Forces 13 101 12 [1,6,11,4,0,8,9,0,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step319211 : Forces 13 101 13 [1,6,0,4,11,8,9,0,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step319212 : Forces 13 101 13 [1,6,12,4,11,8,9,0,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step388061 : Forces 13 101 14 [1,6,0,4,11,8,9,12,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step388062 : Forces 13 101 14 [1,6,13,4,11,8,9,12,10,0,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step388063 : Forces 13 101 14 [1,6,0,4,11,8,9,12,10,13,3,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step319213 : Forces 13 101 13 [1,6,0,4,11,8,9,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step388061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388062⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319214 : Forces 13 101 13 [1,6,0,4,11,8,9,0,10,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step226371 : Forces 13 101 12 [1,6,0,4,11,8,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step319211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319212⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319213⟩, True.intro⟩, step319214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319215 : Forces 13 101 13 [1,6,0,4,0,8,9,11,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step388064 : Forces 13 101 14 [1,6,12,4,0,8,9,11,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step388065 : Forces 13 101 14 [1,6,12,4,13,8,9,11,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step388066 : Forces 13 101 14 [1,6,12,4,0,8,9,11,10,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step319216 : Forces 13 101 13 [1,6,12,4,0,8,9,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step388064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388065⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319217 : Forces 13 101 13 [1,6,0,4,12,8,9,11,10,0,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step319218 : Forces 13 101 13 [1,6,0,4,0,8,9,11,10,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step226372 : Forces 13 101 12 [1,6,0,4,0,8,9,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step319215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319216⟩, True.intro⟩, step319217⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319219 : Forces 13 101 13 [1,6,0,4,0,8,9,0,10,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step319220 : Forces 13 101 13 [1,6,12,4,0,8,9,0,10,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step319221 : Forces 13 101 13 [1,6,0,4,12,8,9,0,10,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step319222 : Forces 13 101 13 [1,6,0,4,0,8,9,12,10,11,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step226373 : Forces 13 101 12 [1,6,0,4,0,8,9,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step319219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319220⟩, True.intro⟩, step319221⟩, True.intro⟩, True.intro⟩, step319222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148656 : Forces 13 101 11 [1,6,0,4,0,8,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step226369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226370⟩, True.intro⟩, step226371⟩, True.intro⟩, True.intro⟩, step226372⟩, True.intro⟩, step226373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226374 : Forces 13 101 12 [1,6,0,4,0,8,9,0,0,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step226375 : Forces 13 101 12 [1,6,11,4,0,8,9,0,0,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step226376 : Forces 13 101 12 [1,6,0,4,11,8,9,0,0,10,3,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step319223 : Forces 13 101 13 [1,6,0,4,0,8,9,11,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step319224 : Forces 13 101 13 [1,6,12,4,0,8,9,11,0,10,3,2] [] Required := by
  refine priced 3 [(1,p 0x1525281a2948)] ?_
  decide +kernel

theorem step319225 : Forces 13 101 13 [1,6,0,4,12,8,9,11,0,10,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step424800 : Forces 13 101 15 [1,6,0,4,0,8,9,11,12,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step424801 : Forces 13 101 15 [1,6,14,4,0,8,9,11,12,10,3,2] [] Required := by
  refine collision 0 4 8 11 25 ?_
  decide +kernel

theorem step424802 : Forces 13 101 15 [1,6,0,4,14,8,9,11,12,10,3,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step388067 : Forces 13 101 14 [1,6,0,4,0,8,9,11,12,10,3,2] [] Required := by
  refine splitGap ?_ step424800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424801⟩, True.intro⟩, step424802⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319226 : Forces 13 101 13 [1,6,0,4,0,8,9,11,12,10,3,2] [] Required := by
  refine advance 9 11 ?_ step388067
  decide +kernel

theorem step226377 : Forces 13 101 12 [1,6,0,4,0,8,9,11,0,10,3,2] [] Required := by
  refine splitGap ?_ step319223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319224⟩, True.intro⟩, step319225⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319226⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319227 : Forces 13 101 13 [1,6,0,4,0,8,9,0,11,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step319228 : Forces 13 101 13 [1,6,12,4,0,8,9,0,11,10,3,2] [] Required := by
  refine priced 3 [(1,p 0x1321071a2948)] ?_
  decide +kernel

theorem step319229 : Forces 13 101 13 [1,6,0,4,12,8,9,0,11,10,3,2] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step319230 : Forces 13 101 13 [1,6,0,4,0,8,9,12,11,10,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step226378 : Forces 13 101 12 [1,6,0,4,0,8,9,0,11,10,3,2] [] Required := by
  refine splitGap ?_ step319227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319228⟩, True.intro⟩, step319229⟩, True.intro⟩, True.intro⟩, step319230⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148657 : Forces 13 101 11 [1,6,0,4,0,8,9,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step226374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226375⟩, True.intro⟩, step226376⟩, True.intro⟩, True.intro⟩, step226377⟩, step226378⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86975 : Forces 13 101 10 [1,6,0,4,0,8,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step148652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148653⟩, True.intro⟩, step148654⟩, True.intro⟩, True.intro⟩, step148655⟩, step148656⟩, step148657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148658 : Forces 13 101 11 [1,6,0,4,0,8,0,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step148659 : Forces 13 101 11 [1,6,10,4,0,8,0,9,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step226379 : Forces 13 101 12 [1,6,0,4,10,8,0,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step226380 : Forces 13 101 12 [1,6,11,4,10,8,0,9,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step319231 : Forces 13 101 13 [1,6,0,4,10,8,11,9,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step319232 : Forces 13 101 13 [1,6,12,4,10,8,11,9,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step388068 : Forces 13 101 14 [1,6,0,4,10,8,11,9,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step388069 : Forces 13 101 14 [1,6,13,4,10,8,11,9,12,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step388070 : Forces 13 101 14 [1,6,0,4,10,8,11,9,12,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step319233 : Forces 13 101 13 [1,6,0,4,10,8,11,9,12,0,3,2] [] Required := by
  refine splitGap ?_ step388068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388069⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388071 : Forces 13 101 14 [1,6,0,4,10,8,11,9,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step388072 : Forces 13 101 14 [1,6,13,4,10,8,11,9,0,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step388073 : Forces 13 101 14 [1,6,0,4,10,8,11,9,13,12,3,2] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step319234 : Forces 13 101 13 [1,6,0,4,10,8,11,9,0,12,3,2] [] Required := by
  refine splitGap ?_ step388071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388073⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226381 : Forces 13 101 12 [1,6,0,4,10,8,11,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step319231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319232⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319233⟩, step319234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319235 : Forces 13 101 13 [1,6,0,4,10,8,0,9,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step319236 : Forces 13 101 13 [1,6,12,4,10,8,0,9,11,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step319237 : Forces 13 101 13 [1,6,0,4,10,8,12,9,11,0,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step388074 : Forces 13 101 14 [1,6,0,4,10,8,0,9,11,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step388075 : Forces 13 101 14 [1,6,13,4,10,8,0,9,11,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step388076 : Forces 13 101 14 [1,6,0,4,10,8,13,9,11,12,3,2] [] Required := by
  refine collision 3 7 7 11 35 ?_
  decide +kernel

theorem step319238 : Forces 13 101 13 [1,6,0,4,10,8,0,9,11,12,3,2] [] Required := by
  refine splitGap ?_ step388074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388075⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388076⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226382 : Forces 13 101 12 [1,6,0,4,10,8,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step319235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319236⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319237⟩, True.intro⟩, True.intro⟩, step319238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226383 : Forces 13 101 12 [1,6,0,4,10,8,0,9,0,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step148660 : Forces 13 101 11 [1,6,0,4,10,8,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step226379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226380⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226381⟩, True.intro⟩, step226382⟩, step226383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226384 : Forces 13 101 12 [1,6,0,4,0,8,10,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step226385 : Forces 13 101 12 [1,6,11,4,0,8,10,9,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step226386 : Forces 13 101 12 [1,6,0,4,11,8,10,9,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step319239 : Forces 13 101 13 [1,6,0,4,0,8,10,9,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step319240 : Forces 13 101 13 [1,6,12,4,0,8,10,9,11,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step319241 : Forces 13 101 13 [1,6,0,4,12,8,10,9,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step388077 : Forces 13 101 14 [1,6,0,4,0,8,10,9,11,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step388078 : Forces 13 101 14 [1,6,13,4,0,8,10,9,11,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step388079 : Forces 13 101 14 [1,6,0,4,13,8,10,9,11,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step319242 : Forces 13 101 13 [1,6,0,4,0,8,10,9,11,12,3,2] [] Required := by
  refine splitGap ?_ step388077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388078⟩, True.intro⟩, step388079⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226387 : Forces 13 101 12 [1,6,0,4,0,8,10,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step319239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319240⟩, True.intro⟩, step319241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319243 : Forces 13 101 13 [1,6,0,4,0,8,10,9,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step319244 : Forces 13 101 13 [1,6,12,4,0,8,10,9,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step319245 : Forces 13 101 13 [1,6,0,4,12,8,10,9,0,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step388080 : Forces 13 101 14 [1,6,0,4,0,8,10,9,12,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step388081 : Forces 13 101 14 [1,6,13,4,0,8,10,9,12,11,3,2] [] Required := by
  refine collision 1 4 8 10 23 ?_
  decide +kernel

theorem step388082 : Forces 13 101 14 [1,6,0,4,13,8,10,9,12,11,3,2] [] Required := by
  refine collision 3 7 7 11 35 ?_
  decide +kernel

theorem step319246 : Forces 13 101 13 [1,6,0,4,0,8,10,9,12,11,3,2] [] Required := by
  refine splitGap ?_ step388080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388081⟩, True.intro⟩, step388082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226388 : Forces 13 101 12 [1,6,0,4,0,8,10,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step319243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319244⟩, True.intro⟩, step319245⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319246⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148661 : Forces 13 101 11 [1,6,0,4,0,8,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step226384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226385⟩, True.intro⟩, step226386⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226387⟩, step226388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226389 : Forces 13 101 12 [1,6,0,4,0,8,0,9,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step319247 : Forces 13 101 13 [1,6,11,4,0,8,0,9,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step319248 : Forces 13 101 13 [1,6,11,4,12,8,0,9,10,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step319249 : Forces 13 101 13 [1,6,11,4,0,8,12,9,10,0,3,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step319250 : Forces 13 101 13 [1,6,11,4,0,8,0,9,10,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step226390 : Forces 13 101 12 [1,6,11,4,0,8,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step319247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319248⟩, True.intro⟩, step319249⟩, True.intro⟩, True.intro⟩, step319250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226391 : Forces 13 101 12 [1,6,0,4,11,8,0,9,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step226392 : Forces 13 101 12 [1,6,0,4,0,8,11,9,10,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step319251 : Forces 13 101 13 [1,6,0,4,0,8,0,9,10,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step319252 : Forces 13 101 13 [1,6,12,4,0,8,0,9,10,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step319253 : Forces 13 101 13 [1,6,0,4,12,8,0,9,10,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step319254 : Forces 13 101 13 [1,6,0,4,0,8,12,9,10,11,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step226393 : Forces 13 101 12 [1,6,0,4,0,8,0,9,10,11,3,2] [] Required := by
  refine splitGap ?_ step319251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319252⟩, True.intro⟩, step319253⟩, True.intro⟩, step319254⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148662 : Forces 13 101 11 [1,6,0,4,0,8,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step226389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226390⟩, True.intro⟩, step226391⟩, True.intro⟩, step226392⟩, True.intro⟩, True.intro⟩, step226393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226394 : Forces 13 101 12 [1,6,0,4,0,8,0,9,0,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step226395 : Forces 13 101 12 [1,6,11,4,0,8,0,9,0,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step226396 : Forces 13 101 12 [1,6,0,4,11,8,0,9,0,10,3,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step319255 : Forces 13 101 13 [1,6,0,4,0,8,11,9,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step319256 : Forces 13 101 13 [1,6,12,4,0,8,11,9,0,10,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step319257 : Forces 13 101 13 [1,6,0,4,12,8,11,9,0,10,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step424803 : Forces 13 101 15 [1,6,0,4,0,8,11,9,12,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step424804 : Forces 13 101 15 [1,6,14,4,0,8,11,9,12,10,3,2] [] Required := by
  refine collision 0 4 8 11 25 ?_
  decide +kernel

theorem step424805 : Forces 13 101 15 [1,6,0,4,14,8,11,9,12,10,3,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step388083 : Forces 13 101 14 [1,6,0,4,0,8,11,9,12,10,3,2] [] Required := by
  refine splitGap ?_ step424803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424804⟩, True.intro⟩, step424805⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319258 : Forces 13 101 13 [1,6,0,4,0,8,11,9,12,10,3,2] [] Required := by
  refine advance 9 11 ?_ step388083
  decide +kernel

theorem step226397 : Forces 13 101 12 [1,6,0,4,0,8,11,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step319255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319256⟩, True.intro⟩, step319257⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319258⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319259 : Forces 13 101 13 [1,6,0,4,0,8,0,9,11,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step319260 : Forces 13 101 13 [1,6,12,4,0,8,0,9,11,10,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x1120e61a3148),(3333,p 0x739c294a)] ?_
  decide +kernel

theorem step319261 : Forces 13 101 13 [1,6,0,4,12,8,0,9,11,10,3,2] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step319262 : Forces 13 101 13 [1,6,0,4,0,8,12,9,11,10,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step226398 : Forces 13 101 12 [1,6,0,4,0,8,0,9,11,10,3,2] [] Required := by
  refine splitGap ?_ step319259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319260⟩, True.intro⟩, step319261⟩, True.intro⟩, step319262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148663 : Forces 13 101 11 [1,6,0,4,0,8,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step226394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226395⟩, True.intro⟩, step226396⟩, True.intro⟩, step226397⟩, True.intro⟩, step226398⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86976 : Forces 13 101 10 [1,6,0,4,0,8,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step148658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148659⟩, True.intro⟩, step148660⟩, True.intro⟩, step148661⟩, True.intro⟩, step148662⟩, step148663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148664 : Forces 13 101 11 [1,6,0,4,0,8,0,0,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step226399 : Forces 13 101 12 [1,6,10,4,0,8,0,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step226400 : Forces 13 101 12 [1,6,10,4,11,8,0,0,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step319263 : Forces 13 101 13 [1,6,10,4,0,8,11,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step319264 : Forces 13 101 13 [1,6,10,4,12,8,11,0,9,0,3,2] [] Required := by
  refine collision 1 4 4 6 20 ?_
  decide +kernel

theorem step319265 : Forces 13 101 13 [1,6,10,4,0,8,11,12,9,0,3,2] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step319266 : Forces 13 101 13 [1,6,10,4,0,8,11,0,9,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step226401 : Forces 13 101 12 [1,6,10,4,0,8,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step319263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319264⟩, True.intro⟩, True.intro⟩, step319265⟩, True.intro⟩, step319266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226402 : Forces 13 101 12 [1,6,10,4,0,8,0,11,9,0,3,2] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step226403 : Forces 13 101 12 [1,6,10,4,0,8,0,0,9,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step148665 : Forces 13 101 11 [1,6,10,4,0,8,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step226399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226400⟩, True.intro⟩, step226401⟩, step226402⟩, True.intro⟩, step226403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226404 : Forces 13 101 12 [1,6,0,4,10,8,0,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step226405 : Forces 13 101 12 [1,6,11,4,10,8,0,0,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step319267 : Forces 13 101 13 [1,6,0,4,10,8,11,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step319268 : Forces 13 101 13 [1,6,12,4,10,8,11,0,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step388084 : Forces 13 101 14 [1,6,0,4,10,8,11,12,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step388085 : Forces 13 101 14 [1,6,13,4,10,8,11,12,9,0,3,2] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step388086 : Forces 13 101 14 [1,6,0,4,10,8,11,12,9,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step319269 : Forces 13 101 13 [1,6,0,4,10,8,11,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step388084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388087 : Forces 13 101 14 [1,6,0,4,10,8,11,0,9,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step388088 : Forces 13 101 14 [1,6,13,4,10,8,11,0,9,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step388089 : Forces 13 101 14 [1,6,0,4,10,8,11,13,9,12,3,2] [] Required := by
  refine collision 6 8 8 11 24 ?_
  decide +kernel

theorem step319270 : Forces 13 101 13 [1,6,0,4,10,8,11,0,9,12,3,2] [] Required := by
  refine splitGap ?_ step388087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226406 : Forces 13 101 12 [1,6,0,4,10,8,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step319267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319268⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319269⟩, True.intro⟩, step319270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319271 : Forces 13 101 13 [1,6,0,4,10,8,0,11,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step319272 : Forces 13 101 13 [1,6,12,4,10,8,0,11,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step319273 : Forces 13 101 13 [1,6,0,4,10,8,12,11,9,0,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step388090 : Forces 13 101 14 [1,6,0,4,10,8,0,11,9,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step388091 : Forces 13 101 14 [1,6,13,4,10,8,0,11,9,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step388092 : Forces 13 101 14 [1,6,0,4,10,8,13,11,9,12,3,2] [] Required := by
  refine collision 6 8 8 11 24 ?_
  decide +kernel

theorem step319274 : Forces 13 101 13 [1,6,0,4,10,8,0,11,9,12,3,2] [] Required := by
  refine splitGap ?_ step388090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388091⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388092⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226407 : Forces 13 101 12 [1,6,0,4,10,8,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step319271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319272⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319273⟩, True.intro⟩, True.intro⟩, step319274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226408 : Forces 13 101 12 [1,6,0,4,10,8,0,0,9,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step148666 : Forces 13 101 11 [1,6,0,4,10,8,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step226404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226405⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226406⟩, step226407⟩, True.intro⟩, step226408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226409 : Forces 13 101 12 [1,6,0,4,0,8,10,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step226410 : Forces 13 101 12 [1,6,11,4,0,8,10,0,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step319275 : Forces 13 101 13 [1,6,0,4,11,8,10,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step319276 : Forces 13 101 13 [1,6,12,4,11,8,10,0,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step388093 : Forces 13 101 14 [1,6,0,4,11,8,10,12,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step388094 : Forces 13 101 14 [1,6,13,4,11,8,10,12,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step388095 : Forces 13 101 14 [1,6,0,4,11,8,10,12,9,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step319277 : Forces 13 101 13 [1,6,0,4,11,8,10,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step388093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388094⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319278 : Forces 13 101 13 [1,6,0,4,11,8,10,0,9,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step226411 : Forces 13 101 12 [1,6,0,4,11,8,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step319275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319276⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319277⟩, True.intro⟩, step319278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319279 : Forces 13 101 13 [1,6,0,4,0,8,10,11,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step319280 : Forces 13 101 13 [1,6,12,4,0,8,10,11,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step319281 : Forces 13 101 13 [1,6,0,4,12,8,10,11,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step319282 : Forces 13 101 13 [1,6,0,4,0,8,10,11,9,12,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step226412 : Forces 13 101 12 [1,6,0,4,0,8,10,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step319279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319280⟩, True.intro⟩, step319281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319283 : Forces 13 101 13 [1,6,0,4,0,8,10,0,9,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step319284 : Forces 13 101 13 [1,6,12,4,0,8,10,0,9,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step319285 : Forces 13 101 13 [1,6,0,4,12,8,10,0,9,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step388096 : Forces 13 101 14 [1,6,0,4,0,8,10,12,9,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step388097 : Forces 13 101 14 [1,6,13,4,0,8,10,12,9,11,3,2] [] Required := by
  refine collision 1 4 8 11 23 ?_
  decide +kernel

theorem step388098 : Forces 13 101 14 [1,6,0,4,13,8,10,12,9,11,3,2] [] Required := by
  refine collision 3 6 8 12 25 ?_
  decide +kernel

theorem step319286 : Forces 13 101 13 [1,6,0,4,0,8,10,12,9,11,3,2] [] Required := by
  refine splitGap ?_ step388096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388097⟩, True.intro⟩, step388098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226413 : Forces 13 101 12 [1,6,0,4,0,8,10,0,9,11,3,2] [] Required := by
  refine splitGap ?_ step319283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319284⟩, True.intro⟩, step319285⟩, True.intro⟩, True.intro⟩, step319286⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148667 : Forces 13 101 11 [1,6,0,4,0,8,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step226409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226410⟩, True.intro⟩, step226411⟩, True.intro⟩, True.intro⟩, step226412⟩, True.intro⟩, step226413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226414 : Forces 13 101 12 [1,6,0,4,0,8,0,10,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step319287 : Forces 13 101 13 [1,6,11,4,0,8,0,10,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step319288 : Forces 13 101 13 [1,6,11,4,12,8,0,10,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step319289 : Forces 13 101 13 [1,6,11,4,0,8,12,10,9,0,3,2] [] Required := by
  refine collision 0 4 6 8 22 ?_
  decide +kernel

theorem step319290 : Forces 13 101 13 [1,6,11,4,0,8,0,10,9,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step226415 : Forces 13 101 12 [1,6,11,4,0,8,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step319287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319288⟩, True.intro⟩, step319289⟩, True.intro⟩, True.intro⟩, step319290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226416 : Forces 13 101 12 [1,6,0,4,11,8,0,10,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step226417 : Forces 13 101 12 [1,6,0,4,0,8,11,10,9,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step319291 : Forces 13 101 13 [1,6,0,4,0,8,0,10,9,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step319292 : Forces 13 101 13 [1,6,12,4,0,8,0,10,9,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step319293 : Forces 13 101 13 [1,6,0,4,12,8,0,10,9,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step319294 : Forces 13 101 13 [1,6,0,4,0,8,12,10,9,11,3,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step226418 : Forces 13 101 12 [1,6,0,4,0,8,0,10,9,11,3,2] [] Required := by
  refine splitGap ?_ step319291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319292⟩, True.intro⟩, step319293⟩, True.intro⟩, step319294⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148668 : Forces 13 101 11 [1,6,0,4,0,8,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step226414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226415⟩, True.intro⟩, step226416⟩, True.intro⟩, step226417⟩, True.intro⟩, True.intro⟩, step226418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226419 : Forces 13 101 12 [1,6,0,4,0,8,0,0,9,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step226420 : Forces 13 101 12 [1,6,11,4,0,8,0,0,9,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step226421 : Forces 13 101 12 [1,6,0,4,11,8,0,0,9,10,3,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step226422 : Forces 13 101 12 [1,6,0,4,0,8,11,0,9,10,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step319295 : Forces 13 101 13 [1,6,0,4,0,8,0,11,9,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step319296 : Forces 13 101 13 [1,6,12,4,0,8,0,11,9,10,3,2] [] Required := by
  refine collision 1 4 8 11 22 ?_
  decide +kernel

theorem step319297 : Forces 13 101 13 [1,6,0,4,12,8,0,11,9,10,3,2] [] Required := by
  refine collision 3 6 8 12 24 ?_
  decide +kernel

theorem step319298 : Forces 13 101 13 [1,6,0,4,0,8,12,11,9,10,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step226423 : Forces 13 101 12 [1,6,0,4,0,8,0,11,9,10,3,2] [] Required := by
  refine splitGap ?_ step319295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319296⟩, True.intro⟩, step319297⟩, True.intro⟩, step319298⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148669 : Forces 13 101 11 [1,6,0,4,0,8,0,0,9,10,3,2] [] Required := by
  refine splitGap ?_ step226419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226420⟩, True.intro⟩, step226421⟩, True.intro⟩, step226422⟩, step226423⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86977 : Forces 13 101 10 [1,6,0,4,0,8,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step148664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148665⟩, True.intro⟩, step148666⟩, True.intro⟩, step148667⟩, step148668⟩, True.intro⟩, step148669⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
