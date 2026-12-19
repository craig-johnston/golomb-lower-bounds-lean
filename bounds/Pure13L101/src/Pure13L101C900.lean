import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step70260 : Forces 13 101 10 [1,3,0,0,0,0,5,7,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step70261 : Forces 13 101 10 [1,3,9,0,0,0,5,7,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step127775 : Forces 13 101 11 [1,3,0,9,0,0,5,7,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step127776 : Forces 13 101 11 [1,3,10,9,0,0,5,7,0,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x32992940949c89a2948),(1,p 0x5494a4294a)] ?_
  decide +kernel

theorem step202060 : Forces 13 101 12 [1,3,0,9,10,0,5,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step371198 : Forces 13 101 14 [1,3,11,9,10,0,5,7,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step371199 : Forces 13 101 14 [1,3,11,9,10,13,5,7,0,0,6,2] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step371200 : Forces 13 101 14 [1,3,11,9,10,0,5,7,13,0,6,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step371201 : Forces 13 101 14 [1,3,11,9,10,0,5,7,0,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step292568 : Forces 13 101 13 [1,3,11,9,10,0,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step371198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371199⟩, True.intro⟩, True.intro⟩, step371200⟩, step371201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202061 : Forces 13 101 12 [1,3,11,9,10,0,5,7,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step292568
  decide +kernel

theorem step371202 : Forces 13 101 14 [1,3,0,9,10,11,5,7,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step371203 : Forces 13 101 14 [1,3,13,9,10,11,5,7,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step415181 : Forces 13 101 15 [1,3,0,9,10,11,5,7,13,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415182 : Forces 13 101 15 [1,3,14,9,10,11,5,7,13,0,6,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step415183 : Forces 13 101 15 [1,3,0,9,10,11,5,7,13,14,6,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step371204 : Forces 13 101 14 [1,3,0,9,10,11,5,7,13,0,6,2] [] Required := by
  refine splitGap ?_ step415181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371205 : Forces 13 101 14 [1,3,0,9,10,11,5,7,0,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step292569 : Forces 13 101 13 [1,3,0,9,10,11,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step371202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371203⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371204⟩, step371205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202062 : Forces 13 101 12 [1,3,0,9,10,11,5,7,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step292569
  decide +kernel

theorem step371206 : Forces 13 101 14 [1,3,0,9,10,0,5,7,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step415184 : Forces 13 101 15 [1,3,13,9,10,0,5,7,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step415185 : Forces 13 101 15 [1,3,13,9,10,14,5,7,11,0,6,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step415186 : Forces 13 101 15 [1,3,13,9,10,0,5,7,11,14,6,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step371207 : Forces 13 101 14 [1,3,13,9,10,0,5,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step415184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415185⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371208 : Forces 13 101 14 [1,3,0,9,10,13,5,7,11,0,6,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step371209 : Forces 13 101 14 [1,3,0,9,10,0,5,7,11,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step292570 : Forces 13 101 13 [1,3,0,9,10,0,5,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step371206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371207⟩, True.intro⟩, True.intro⟩, step371208⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202063 : Forces 13 101 12 [1,3,0,9,10,0,5,7,11,0,6,2] [] Required := by
  refine advance 6 8 ?_ step292570
  decide +kernel

theorem step202064 : Forces 13 101 12 [1,3,0,9,10,0,5,7,0,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step127777 : Forces 13 101 11 [1,3,0,9,10,0,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step202060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202061⟩, True.intro⟩, True.intro⟩, step202062⟩, True.intro⟩, True.intro⟩, step202063⟩, step202064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202065 : Forces 13 101 12 [1,3,0,9,0,10,5,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step202066 : Forces 13 101 12 [1,3,11,9,0,10,5,7,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step371210 : Forces 13 101 14 [1,3,0,9,11,10,5,7,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step371211 : Forces 13 101 14 [1,3,13,9,11,10,5,7,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step371212 : Forces 13 101 14 [1,3,0,9,11,10,5,7,13,0,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step371213 : Forces 13 101 14 [1,3,0,9,11,10,5,7,0,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step292571 : Forces 13 101 13 [1,3,0,9,11,10,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step371210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371211⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371212⟩, step371213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202067 : Forces 13 101 12 [1,3,0,9,11,10,5,7,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step292571
  decide +kernel

theorem step371214 : Forces 13 101 14 [1,3,0,9,0,10,5,7,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step371215 : Forces 13 101 14 [1,3,13,9,0,10,5,7,11,0,6,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step371216 : Forces 13 101 14 [1,3,0,9,13,10,5,7,11,0,6,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step415187 : Forces 13 101 15 [1,3,0,9,0,10,5,7,11,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step415188 : Forces 13 101 15 [1,3,14,9,0,10,5,7,11,13,6,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step415189 : Forces 13 101 15 [1,3,0,9,14,10,5,7,11,13,6,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step371217 : Forces 13 101 14 [1,3,0,9,0,10,5,7,11,13,6,2] [] Required := by
  refine splitGap ?_ step415187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415188⟩, True.intro⟩, step415189⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292572 : Forces 13 101 13 [1,3,0,9,0,10,5,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step371214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371215⟩, True.intro⟩, step371216⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202068 : Forces 13 101 12 [1,3,0,9,0,10,5,7,11,0,6,2] [] Required := by
  refine advance 6 8 ?_ step292572
  decide +kernel

theorem step371218 : Forces 13 101 14 [1,3,0,9,0,10,5,7,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step371219 : Forces 13 101 14 [1,3,13,9,0,10,5,7,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step371220 : Forces 13 101 14 [1,3,0,9,13,10,5,7,0,11,6,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step415190 : Forces 13 101 15 [1,3,0,9,0,10,5,7,13,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step415191 : Forces 13 101 15 [1,3,14,9,0,10,5,7,13,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step415192 : Forces 13 101 15 [1,3,0,9,14,10,5,7,13,11,6,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step371221 : Forces 13 101 14 [1,3,0,9,0,10,5,7,13,11,6,2] [] Required := by
  refine splitGap ?_ step415190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415191⟩, True.intro⟩, step415192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292573 : Forces 13 101 13 [1,3,0,9,0,10,5,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step371218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371219⟩, True.intro⟩, step371220⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371221⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202069 : Forces 13 101 12 [1,3,0,9,0,10,5,7,0,11,6,2] [] Required := by
  refine advance 6 8 ?_ step292573
  decide +kernel

theorem step127778 : Forces 13 101 11 [1,3,0,9,0,10,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step202065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202066⟩, True.intro⟩, step202067⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202068⟩, step202069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202070 : Forces 13 101 12 [1,3,0,9,0,0,5,7,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step202071 : Forces 13 101 12 [1,3,11,9,0,0,5,7,10,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x294a1a294a)] ?_
  decide +kernel

theorem step371222 : Forces 13 101 14 [1,3,0,9,11,0,5,7,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step371223 : Forces 13 101 14 [1,3,13,9,11,0,5,7,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step415193 : Forces 13 101 15 [1,3,0,9,11,13,5,7,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415194 : Forces 13 101 15 [1,3,14,9,11,13,5,7,10,0,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step415195 : Forces 13 101 15 [1,3,0,9,11,13,5,7,10,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step371224 : Forces 13 101 14 [1,3,0,9,11,13,5,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step415193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415194⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415196 : Forces 13 101 15 [1,3,0,9,11,0,5,7,10,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step415197 : Forces 13 101 15 [1,3,14,9,11,0,5,7,10,13,6,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step415198 : Forces 13 101 15 [1,3,0,9,11,14,5,7,10,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step371225 : Forces 13 101 14 [1,3,0,9,11,0,5,7,10,13,6,2] [] Required := by
  refine splitGap ?_ step415196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415197⟩, True.intro⟩, True.intro⟩, step415198⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292574 : Forces 13 101 13 [1,3,0,9,11,0,5,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step371222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371223⟩, True.intro⟩, True.intro⟩, step371224⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202072 : Forces 13 101 12 [1,3,0,9,11,0,5,7,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step292574
  decide +kernel

theorem step371226 : Forces 13 101 14 [1,3,0,9,0,11,5,7,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step371227 : Forces 13 101 14 [1,3,13,9,0,11,5,7,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step371228 : Forces 13 101 14 [1,3,0,9,13,11,5,7,10,0,6,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step371229 : Forces 13 101 14 [1,3,0,9,0,11,5,7,10,13,6,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step292575 : Forces 13 101 13 [1,3,0,9,0,11,5,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step371226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371227⟩, True.intro⟩, step371228⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202073 : Forces 13 101 12 [1,3,0,9,0,11,5,7,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step292575
  decide +kernel

theorem step202074 : Forces 13 101 12 [1,3,0,9,0,0,5,7,10,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step127779 : Forces 13 101 11 [1,3,0,9,0,0,5,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step202070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202071⟩, True.intro⟩, step202072⟩, step202073⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202075 : Forces 13 101 12 [1,3,0,9,0,0,5,7,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step202076 : Forces 13 101 12 [1,3,11,9,0,0,5,7,0,10,6,2] [] Required := by
  refine priced 8 [(1,p 0xa92940949c79a2948),(1,p 0x4c94a079a2948),(1,p 0x4c94a07962948)] ?_
  decide +kernel

theorem step371230 : Forces 13 101 14 [1,3,0,9,11,0,5,7,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step371231 : Forces 13 101 14 [1,3,13,9,11,0,5,7,0,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step371232 : Forces 13 101 14 [1,3,0,9,11,13,5,7,0,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step371233 : Forces 13 101 14 [1,3,0,9,11,0,5,7,13,10,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step292576 : Forces 13 101 13 [1,3,0,9,11,0,5,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step371230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371231⟩, True.intro⟩, True.intro⟩, step371232⟩, True.intro⟩, True.intro⟩, step371233⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202077 : Forces 13 101 12 [1,3,0,9,11,0,5,7,0,10,6,2] [] Required := by
  refine advance 6 8 ?_ step292576
  decide +kernel

theorem step202078 : Forces 13 101 12 [1,3,0,9,0,11,5,7,0,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step202079 : Forces 13 101 12 [1,3,0,9,0,0,5,7,11,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step127780 : Forces 13 101 11 [1,3,0,9,0,0,5,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step202075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202076⟩, True.intro⟩, step202077⟩, step202078⟩, True.intro⟩, True.intro⟩, step202079⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70262 : Forces 13 101 10 [1,3,0,9,0,0,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step127775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127776⟩, True.intro⟩, step127777⟩, step127778⟩, True.intro⟩, True.intro⟩, step127779⟩, step127780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127781 : Forces 13 101 11 [1,3,0,0,9,0,5,7,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step127782 : Forces 13 101 11 [1,3,10,0,9,0,5,7,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step202080 : Forces 13 101 12 [1,3,0,10,9,0,5,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step371234 : Forces 13 101 14 [1,3,11,10,9,0,5,7,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step371235 : Forces 13 101 14 [1,3,11,10,9,13,5,7,0,0,6,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step371236 : Forces 13 101 14 [1,3,11,10,9,0,5,7,13,0,6,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step371237 : Forces 13 101 14 [1,3,11,10,9,0,5,7,0,13,6,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step292577 : Forces 13 101 13 [1,3,11,10,9,0,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step371234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371235⟩, True.intro⟩, True.intro⟩, step371236⟩, step371237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202081 : Forces 13 101 12 [1,3,11,10,9,0,5,7,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step292577
  decide +kernel

theorem step371238 : Forces 13 101 14 [1,3,0,10,9,11,5,7,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step371239 : Forces 13 101 14 [1,3,13,10,9,11,5,7,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step371240 : Forces 13 101 14 [1,3,0,10,9,11,5,7,13,0,6,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step371241 : Forces 13 101 14 [1,3,0,10,9,11,5,7,0,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step292578 : Forces 13 101 13 [1,3,0,10,9,11,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step371238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371239⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371240⟩, step371241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202082 : Forces 13 101 12 [1,3,0,10,9,11,5,7,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step292578
  decide +kernel

theorem step371242 : Forces 13 101 14 [1,3,0,10,9,0,5,7,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step371243 : Forces 13 101 14 [1,3,13,10,9,0,5,7,11,0,6,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step371244 : Forces 13 101 14 [1,3,0,10,9,13,5,7,11,0,6,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step371245 : Forces 13 101 14 [1,3,0,10,9,0,5,7,11,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step292579 : Forces 13 101 13 [1,3,0,10,9,0,5,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step371242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371243⟩, True.intro⟩, True.intro⟩, step371244⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202083 : Forces 13 101 12 [1,3,0,10,9,0,5,7,11,0,6,2] [] Required := by
  refine advance 6 8 ?_ step292579
  decide +kernel

theorem step202084 : Forces 13 101 12 [1,3,0,10,9,0,5,7,0,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step127783 : Forces 13 101 11 [1,3,0,10,9,0,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step202080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202081⟩, True.intro⟩, True.intro⟩, step202082⟩, True.intro⟩, True.intro⟩, step202083⟩, step202084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202085 : Forces 13 101 12 [1,3,0,0,9,10,5,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step202086 : Forces 13 101 12 [1,3,11,0,9,10,5,7,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step371246 : Forces 13 101 14 [1,3,0,11,9,10,5,7,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step371247 : Forces 13 101 14 [1,3,13,11,9,10,5,7,0,0,6,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step371248 : Forces 13 101 14 [1,3,0,11,9,10,5,7,13,0,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step371249 : Forces 13 101 14 [1,3,0,11,9,10,5,7,0,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step292580 : Forces 13 101 13 [1,3,0,11,9,10,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step371246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371248⟩, step371249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202087 : Forces 13 101 12 [1,3,0,11,9,10,5,7,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step292580
  decide +kernel

theorem step371250 : Forces 13 101 14 [1,3,0,0,9,10,5,7,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step371251 : Forces 13 101 14 [1,3,13,0,9,10,5,7,11,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step371252 : Forces 13 101 14 [1,3,0,13,9,10,5,7,11,0,6,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step371253 : Forces 13 101 14 [1,3,0,0,9,10,5,7,11,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step292581 : Forces 13 101 13 [1,3,0,0,9,10,5,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step371250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371251⟩, step371252⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202088 : Forces 13 101 12 [1,3,0,0,9,10,5,7,11,0,6,2] [] Required := by
  refine advance 6 8 ?_ step292581
  decide +kernel

theorem step202089 : Forces 13 101 12 [1,3,0,0,9,10,5,7,0,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step127784 : Forces 13 101 11 [1,3,0,0,9,10,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step202085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202086⟩, step202087⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202088⟩, step202089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202090 : Forces 13 101 12 [1,3,0,0,9,0,5,7,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step202091 : Forces 13 101 12 [1,3,11,0,9,0,5,7,10,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step371254 : Forces 13 101 14 [1,3,0,11,9,0,5,7,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step371255 : Forces 13 101 14 [1,3,13,11,9,0,5,7,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step371256 : Forces 13 101 14 [1,3,0,11,9,13,5,7,10,0,6,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step415199 : Forces 13 101 15 [1,3,0,11,9,0,5,7,10,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step415200 : Forces 13 101 15 [1,3,14,11,9,0,5,7,10,13,6,2] [] Required := by
  refine collision 0 4 8 11 29 ?_
  decide +kernel

theorem step415201 : Forces 13 101 15 [1,3,0,11,9,14,5,7,10,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step371257 : Forces 13 101 14 [1,3,0,11,9,0,5,7,10,13,6,2] [] Required := by
  refine splitGap ?_ step415199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415200⟩, True.intro⟩, True.intro⟩, step415201⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292582 : Forces 13 101 13 [1,3,0,11,9,0,5,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step371254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371255⟩, True.intro⟩, True.intro⟩, step371256⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202092 : Forces 13 101 12 [1,3,0,11,9,0,5,7,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step292582
  decide +kernel

theorem step371258 : Forces 13 101 14 [1,3,0,0,9,11,5,7,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step371259 : Forces 13 101 14 [1,3,13,0,9,11,5,7,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step371260 : Forces 13 101 14 [1,3,0,13,9,11,5,7,10,0,6,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step371261 : Forces 13 101 14 [1,3,0,0,9,11,5,7,10,13,6,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step292583 : Forces 13 101 13 [1,3,0,0,9,11,5,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step371258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371259⟩, step371260⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202093 : Forces 13 101 12 [1,3,0,0,9,11,5,7,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step292583
  decide +kernel

theorem step202094 : Forces 13 101 12 [1,3,0,0,9,0,5,7,10,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step127785 : Forces 13 101 11 [1,3,0,0,9,0,5,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step202090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202091⟩, step202092⟩, True.intro⟩, step202093⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202095 : Forces 13 101 12 [1,3,0,0,9,0,5,7,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step202096 : Forces 13 101 12 [1,3,11,0,9,0,5,7,0,10,6,2] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step371262 : Forces 13 101 14 [1,3,0,11,9,0,5,7,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step371263 : Forces 13 101 14 [1,3,13,11,9,0,5,7,0,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step371264 : Forces 13 101 14 [1,3,0,11,9,13,5,7,0,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step371265 : Forces 13 101 14 [1,3,0,11,9,0,5,7,13,10,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step292584 : Forces 13 101 13 [1,3,0,11,9,0,5,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step371262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371263⟩, True.intro⟩, True.intro⟩, step371264⟩, True.intro⟩, True.intro⟩, step371265⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202097 : Forces 13 101 12 [1,3,0,11,9,0,5,7,0,10,6,2] [] Required := by
  refine advance 6 8 ?_ step292584
  decide +kernel

theorem step202098 : Forces 13 101 12 [1,3,0,0,9,11,5,7,0,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step202099 : Forces 13 101 12 [1,3,0,0,9,0,5,7,11,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step127786 : Forces 13 101 11 [1,3,0,0,9,0,5,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step202095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202096⟩, step202097⟩, True.intro⟩, step202098⟩, True.intro⟩, True.intro⟩, step202099⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70263 : Forces 13 101 10 [1,3,0,0,9,0,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step127781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127782⟩, step127783⟩, True.intro⟩, step127784⟩, True.intro⟩, True.intro⟩, step127785⟩, step127786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127787 : Forces 13 101 11 [1,3,0,0,0,9,5,7,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step127788 : Forces 13 101 11 [1,3,10,0,0,9,5,7,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step202100 : Forces 13 101 12 [1,3,0,10,0,9,5,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step202101 : Forces 13 101 12 [1,3,11,10,0,9,5,7,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step202102 : Forces 13 101 12 [1,3,0,10,11,9,5,7,0,0,6,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step371266 : Forces 13 101 14 [1,3,0,10,0,9,5,7,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step371267 : Forces 13 101 14 [1,3,13,10,0,9,5,7,11,0,6,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step371268 : Forces 13 101 14 [1,3,0,10,13,9,5,7,11,0,6,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step371269 : Forces 13 101 14 [1,3,0,10,0,9,5,7,11,13,6,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step292585 : Forces 13 101 13 [1,3,0,10,0,9,5,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step371266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371267⟩, True.intro⟩, step371268⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202103 : Forces 13 101 12 [1,3,0,10,0,9,5,7,11,0,6,2] [] Required := by
  refine advance 6 8 ?_ step292585
  decide +kernel

theorem step371270 : Forces 13 101 14 [1,3,0,10,0,9,5,7,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step371271 : Forces 13 101 14 [1,3,13,10,0,9,5,7,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step436844 : Forces 13 101 16 [1,3,0,10,13,9,5,7,0,11,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step436845 : Forces 13 101 16 [1,3,15,10,13,9,5,7,0,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step436846 : Forces 13 101 16 [1,3,0,10,13,9,5,7,15,11,6,2] [] Required := by
  refine collision 4 8 8 12 34 ?_
  decide +kernel

theorem step415202 : Forces 13 101 15 [1,3,0,10,13,9,5,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step436844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436845⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436846⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371272 : Forces 13 101 14 [1,3,0,10,13,9,5,7,0,11,6,2] [] Required := by
  refine advance 5 7 ?_ step415202
  decide +kernel

theorem step436847 : Forces 13 101 16 [1,3,0,10,0,9,5,7,13,11,6,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step436848 : Forces 13 101 16 [1,3,15,10,0,9,5,7,13,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step436849 : Forces 13 101 16 [1,3,0,10,15,9,5,7,13,11,6,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step415203 : Forces 13 101 15 [1,3,0,10,0,9,5,7,13,11,6,2] [] Required := by
  refine splitGap ?_ step436847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436848⟩, True.intro⟩, step436849⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371273 : Forces 13 101 14 [1,3,0,10,0,9,5,7,13,11,6,2] [] Required := by
  refine advance 5 7 ?_ step415203
  decide +kernel

theorem step292586 : Forces 13 101 13 [1,3,0,10,0,9,5,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step371270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371271⟩, True.intro⟩, step371272⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371273⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202104 : Forces 13 101 12 [1,3,0,10,0,9,5,7,0,11,6,2] [] Required := by
  refine advance 6 8 ?_ step292586
  decide +kernel

theorem step127789 : Forces 13 101 11 [1,3,0,10,0,9,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step202100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202101⟩, True.intro⟩, step202102⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202103⟩, step202104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202105 : Forces 13 101 12 [1,3,0,0,10,9,5,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step202106 : Forces 13 101 12 [1,3,11,0,10,9,5,7,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step202107 : Forces 13 101 12 [1,3,0,11,10,9,5,7,0,0,6,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step371274 : Forces 13 101 14 [1,3,0,0,10,9,5,7,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step371275 : Forces 13 101 14 [1,3,13,0,10,9,5,7,11,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step371276 : Forces 13 101 14 [1,3,0,13,10,9,5,7,11,0,6,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step371277 : Forces 13 101 14 [1,3,0,0,10,9,5,7,11,13,6,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step292587 : Forces 13 101 13 [1,3,0,0,10,9,5,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step371274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371275⟩, step371276⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202108 : Forces 13 101 12 [1,3,0,0,10,9,5,7,11,0,6,2] [] Required := by
  refine advance 6 8 ?_ step292587
  decide +kernel

theorem step202109 : Forces 13 101 12 [1,3,0,0,10,9,5,7,0,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step127790 : Forces 13 101 11 [1,3,0,0,10,9,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step202105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202106⟩, step202107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202108⟩, step202109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202110 : Forces 13 101 12 [1,3,0,0,0,9,5,7,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step202111 : Forces 13 101 12 [1,3,11,0,0,9,5,7,10,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step371278 : Forces 13 101 14 [1,3,0,11,0,9,5,7,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step371279 : Forces 13 101 14 [1,3,13,11,0,9,5,7,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step371280 : Forces 13 101 14 [1,3,0,11,13,9,5,7,10,0,6,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step371281 : Forces 13 101 14 [1,3,0,11,0,9,5,7,10,13,6,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step292588 : Forces 13 101 13 [1,3,0,11,0,9,5,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step371278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371279⟩, True.intro⟩, step371280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202112 : Forces 13 101 12 [1,3,0,11,0,9,5,7,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step292588
  decide +kernel

theorem step371282 : Forces 13 101 14 [1,3,0,0,11,9,5,7,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step371283 : Forces 13 101 14 [1,3,13,0,11,9,5,7,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step436850 : Forces 13 101 16 [1,3,0,13,11,9,5,7,10,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step436851 : Forces 13 101 16 [1,3,15,13,11,9,5,7,10,0,6,2] [] Required := by
  refine collision 1 4 5 9 31 ?_
  decide +kernel

theorem step436852 : Forces 13 101 16 [1,3,0,13,11,9,5,7,10,15,6,2] [] Required := by
  refine collision 5 8 9 11 21 ?_
  decide +kernel

theorem step415204 : Forces 13 101 15 [1,3,0,13,11,9,5,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step436850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371284 : Forces 13 101 14 [1,3,0,13,11,9,5,7,10,0,6,2] [] Required := by
  refine advance 5 7 ?_ step415204
  decide +kernel

theorem step371285 : Forces 13 101 14 [1,3,0,0,11,9,5,7,10,13,6,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step292589 : Forces 13 101 13 [1,3,0,0,11,9,5,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step371282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371283⟩, step371284⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202113 : Forces 13 101 12 [1,3,0,0,11,9,5,7,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step292589
  decide +kernel

theorem step202114 : Forces 13 101 12 [1,3,0,0,0,9,5,7,10,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step127791 : Forces 13 101 11 [1,3,0,0,0,9,5,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step202110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202111⟩, step202112⟩, step202113⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202115 : Forces 13 101 12 [1,3,0,0,0,9,5,7,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step202116 : Forces 13 101 12 [1,3,11,0,0,9,5,7,0,10,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step371286 : Forces 13 101 14 [1,3,0,11,0,9,5,7,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step371287 : Forces 13 101 14 [1,3,13,11,0,9,5,7,0,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step436853 : Forces 13 101 16 [1,3,0,11,13,9,5,7,0,10,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step436854 : Forces 13 101 16 [1,3,15,11,13,9,5,7,0,10,6,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step436855 : Forces 13 101 16 [1,3,0,11,13,9,5,7,15,10,6,2] [] Required := by
  refine collision 3 6 8 12 33 ?_
  decide +kernel

theorem step415205 : Forces 13 101 15 [1,3,0,11,13,9,5,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step436853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436854⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436855⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371288 : Forces 13 101 14 [1,3,0,11,13,9,5,7,0,10,6,2] [] Required := by
  refine advance 5 7 ?_ step415205
  decide +kernel

theorem step436856 : Forces 13 101 16 [1,3,0,11,0,9,5,7,13,10,6,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step436857 : Forces 13 101 16 [1,3,15,11,0,9,5,7,13,10,6,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step436858 : Forces 13 101 16 [1,3,0,11,15,9,5,7,13,10,6,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step415206 : Forces 13 101 15 [1,3,0,11,0,9,5,7,13,10,6,2] [] Required := by
  refine splitGap ?_ step436856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436857⟩, True.intro⟩, step436858⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371289 : Forces 13 101 14 [1,3,0,11,0,9,5,7,13,10,6,2] [] Required := by
  refine advance 5 7 ?_ step415206
  decide +kernel

theorem step292590 : Forces 13 101 13 [1,3,0,11,0,9,5,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step371286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371287⟩, True.intro⟩, step371288⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202117 : Forces 13 101 12 [1,3,0,11,0,9,5,7,0,10,6,2] [] Required := by
  refine advance 6 8 ?_ step292590
  decide +kernel

theorem step371290 : Forces 13 101 14 [1,3,0,0,11,9,5,7,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step371291 : Forces 13 101 14 [1,3,13,0,11,9,5,7,0,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step436859 : Forces 13 101 16 [1,3,0,13,11,9,5,7,0,10,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step436860 : Forces 13 101 16 [1,3,15,13,11,9,5,7,0,10,6,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step436861 : Forces 13 101 16 [1,3,0,13,11,9,5,7,15,10,6,2] [] Required := by
  refine collision 3 6 8 12 33 ?_
  decide +kernel

theorem step415207 : Forces 13 101 15 [1,3,0,13,11,9,5,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step436859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436860⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436861⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371292 : Forces 13 101 14 [1,3,0,13,11,9,5,7,0,10,6,2] [] Required := by
  refine advance 5 7 ?_ step415207
  decide +kernel

theorem step371293 : Forces 13 101 14 [1,3,0,0,11,9,5,7,13,10,6,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step292591 : Forces 13 101 13 [1,3,0,0,11,9,5,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step371290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371291⟩, step371292⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371293⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202118 : Forces 13 101 12 [1,3,0,0,11,9,5,7,0,10,6,2] [] Required := by
  refine advance 6 8 ?_ step292591
  decide +kernel

theorem step202119 : Forces 13 101 12 [1,3,0,0,0,9,5,7,11,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step127792 : Forces 13 101 11 [1,3,0,0,0,9,5,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step202115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202116⟩, step202117⟩, step202118⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202119⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70264 : Forces 13 101 10 [1,3,0,0,0,9,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step127787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127788⟩, step127789⟩, step127790⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127791⟩, step127792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127793 : Forces 13 101 11 [1,3,0,0,0,0,5,7,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step127794 : Forces 13 101 11 [1,3,10,0,0,0,5,7,9,0,6,2] [] Required := by
  refine priced 2 [(1,p 0xa5287962108),(1,p 0x294a162108)] ?_
  decide +kernel

theorem step202120 : Forces 13 101 12 [1,3,0,10,0,0,5,7,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step202121 : Forces 13 101 12 [1,3,11,10,0,0,5,7,9,0,6,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step202122 : Forces 13 101 12 [1,3,0,10,11,0,5,7,9,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step202123 : Forces 13 101 12 [1,3,0,10,0,11,5,7,9,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step202124 : Forces 13 101 12 [1,3,0,10,0,0,5,7,9,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step127795 : Forces 13 101 11 [1,3,0,10,0,0,5,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step202120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202121⟩, True.intro⟩, step202122⟩, step202123⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202125 : Forces 13 101 12 [1,3,0,0,10,0,5,7,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step202126 : Forces 13 101 12 [1,3,11,0,10,0,5,7,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step202127 : Forces 13 101 12 [1,3,0,11,10,0,5,7,9,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step202128 : Forces 13 101 12 [1,3,0,0,10,11,5,7,9,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step202129 : Forces 13 101 12 [1,3,0,0,10,0,5,7,9,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step127796 : Forces 13 101 11 [1,3,0,0,10,0,5,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step202125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202126⟩, step202127⟩, True.intro⟩, step202128⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202130 : Forces 13 101 12 [1,3,0,0,0,10,5,7,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step202131 : Forces 13 101 12 [1,3,11,0,0,10,5,7,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step371294 : Forces 13 101 14 [1,3,0,11,0,10,5,7,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step371295 : Forces 13 101 14 [1,3,13,11,0,10,5,7,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step415208 : Forces 13 101 15 [1,3,0,11,13,10,5,7,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415209 : Forces 13 101 15 [1,3,14,11,13,10,5,7,9,0,6,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step415210 : Forces 13 101 15 [1,3,0,11,13,10,5,7,9,14,6,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step371296 : Forces 13 101 14 [1,3,0,11,13,10,5,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step415208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415209⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371297 : Forces 13 101 14 [1,3,0,11,0,10,5,7,9,13,6,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step292592 : Forces 13 101 13 [1,3,0,11,0,10,5,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step371294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371295⟩, True.intro⟩, step371296⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202132 : Forces 13 101 12 [1,3,0,11,0,10,5,7,9,0,6,2] [] Required := by
  refine advance 6 8 ?_ step292592
  decide +kernel

theorem step202133 : Forces 13 101 12 [1,3,0,0,11,10,5,7,9,0,6,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step202134 : Forces 13 101 12 [1,3,0,0,0,10,5,7,9,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step127797 : Forces 13 101 11 [1,3,0,0,0,10,5,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step202130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202131⟩, step202132⟩, step202133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127798 : Forces 13 101 11 [1,3,0,0,0,0,5,7,9,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step70265 : Forces 13 101 10 [1,3,0,0,0,0,5,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step127793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127794⟩, step127795⟩, step127796⟩, step127797⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127799 : Forces 13 101 11 [1,3,0,0,0,0,5,7,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step127800 : Forces 13 101 11 [1,3,10,0,0,0,5,7,0,9,6,2] [] Required := by
  refine priced 9999 [(769,p 0xc98940a49c8a268a41852082902),(2308,p 0x94a47962108)] ?_
  decide +kernel

theorem step202135 : Forces 13 101 12 [1,3,0,10,0,0,5,7,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step202136 : Forces 13 101 12 [1,3,11,10,0,0,5,7,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step371298 : Forces 13 101 14 [1,3,0,10,11,0,5,7,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step371299 : Forces 13 101 14 [1,3,13,10,11,0,5,7,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step415211 : Forces 13 101 15 [1,3,0,10,11,13,5,7,0,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415212 : Forces 13 101 15 [1,3,14,10,11,13,5,7,0,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step415213 : Forces 13 101 15 [1,3,0,10,11,13,5,7,14,9,6,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step371300 : Forces 13 101 14 [1,3,0,10,11,13,5,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step415211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415212⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415213⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415214 : Forces 13 101 15 [1,3,0,10,11,0,5,7,13,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step415215 : Forces 13 101 15 [1,3,14,10,11,0,5,7,13,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step415216 : Forces 13 101 15 [1,3,0,10,11,14,5,7,13,9,6,2] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step371301 : Forces 13 101 14 [1,3,0,10,11,0,5,7,13,9,6,2] [] Required := by
  refine splitGap ?_ step415214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415215⟩, True.intro⟩, True.intro⟩, step415216⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292593 : Forces 13 101 13 [1,3,0,10,11,0,5,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step371298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371299⟩, True.intro⟩, True.intro⟩, step371300⟩, True.intro⟩, True.intro⟩, step371301⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202137 : Forces 13 101 12 [1,3,0,10,11,0,5,7,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step292593
  decide +kernel

theorem step371302 : Forces 13 101 14 [1,3,0,10,0,11,5,7,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step371303 : Forces 13 101 14 [1,3,13,10,0,11,5,7,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step371304 : Forces 13 101 14 [1,3,0,10,13,11,5,7,0,9,6,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step415217 : Forces 13 101 15 [1,3,0,10,0,11,5,7,13,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step415218 : Forces 13 101 15 [1,3,14,10,0,11,5,7,13,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step415219 : Forces 13 101 15 [1,3,0,10,14,11,5,7,13,9,6,2] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step371305 : Forces 13 101 14 [1,3,0,10,0,11,5,7,13,9,6,2] [] Required := by
  refine splitGap ?_ step415217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415218⟩, True.intro⟩, step415219⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292594 : Forces 13 101 13 [1,3,0,10,0,11,5,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step371302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371303⟩, True.intro⟩, step371304⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371305⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202138 : Forces 13 101 12 [1,3,0,10,0,11,5,7,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step292594
  decide +kernel

theorem step202139 : Forces 13 101 12 [1,3,0,10,0,0,5,7,11,9,6,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step127801 : Forces 13 101 11 [1,3,0,10,0,0,5,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step202135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202136⟩, True.intro⟩, step202137⟩, step202138⟩, True.intro⟩, True.intro⟩, step202139⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202140 : Forces 13 101 12 [1,3,0,0,10,0,5,7,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step202141 : Forces 13 101 12 [1,3,11,0,10,0,5,7,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step371306 : Forces 13 101 14 [1,3,0,11,10,0,5,7,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step371307 : Forces 13 101 14 [1,3,13,11,10,0,5,7,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step415220 : Forces 13 101 15 [1,3,0,11,10,13,5,7,0,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415221 : Forces 13 101 15 [1,3,14,11,10,13,5,7,0,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step415222 : Forces 13 101 15 [1,3,0,11,10,13,5,7,14,9,6,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step371308 : Forces 13 101 14 [1,3,0,11,10,13,5,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step415220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415221⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415222⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415223 : Forces 13 101 15 [1,3,0,11,10,0,5,7,13,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step415224 : Forces 13 101 15 [1,3,14,11,10,0,5,7,13,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step415225 : Forces 13 101 15 [1,3,0,11,10,14,5,7,13,9,6,2] [] Required := by
  refine collision 3 6 7 11 35 ?_
  decide +kernel

theorem step371309 : Forces 13 101 14 [1,3,0,11,10,0,5,7,13,9,6,2] [] Required := by
  refine splitGap ?_ step415223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415224⟩, True.intro⟩, True.intro⟩, step415225⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292595 : Forces 13 101 13 [1,3,0,11,10,0,5,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step371306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371307⟩, True.intro⟩, True.intro⟩, step371308⟩, True.intro⟩, True.intro⟩, step371309⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202142 : Forces 13 101 12 [1,3,0,11,10,0,5,7,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step292595
  decide +kernel

theorem step371310 : Forces 13 101 14 [1,3,0,0,10,11,5,7,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step371311 : Forces 13 101 14 [1,3,13,0,10,11,5,7,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step371312 : Forces 13 101 14 [1,3,0,13,10,11,5,7,0,9,6,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step415226 : Forces 13 101 15 [1,3,0,0,10,11,5,7,13,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step415227 : Forces 13 101 15 [1,3,14,0,10,11,5,7,13,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step415228 : Forces 13 101 15 [1,3,0,14,10,11,5,7,13,9,6,2] [] Required := by
  refine collision 3 6 7 11 35 ?_
  decide +kernel

theorem step371313 : Forces 13 101 14 [1,3,0,0,10,11,5,7,13,9,6,2] [] Required := by
  refine splitGap ?_ step415226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415227⟩, step415228⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292596 : Forces 13 101 13 [1,3,0,0,10,11,5,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step371310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371311⟩, step371312⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371313⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202143 : Forces 13 101 12 [1,3,0,0,10,11,5,7,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step292596
  decide +kernel

theorem step202144 : Forces 13 101 12 [1,3,0,0,10,0,5,7,11,9,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step127802 : Forces 13 101 11 [1,3,0,0,10,0,5,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step202140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202141⟩, step202142⟩, True.intro⟩, step202143⟩, True.intro⟩, True.intro⟩, step202144⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127803 : Forces 13 101 11 [1,3,0,0,0,10,5,7,0,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step127804 : Forces 13 101 11 [1,3,0,0,0,0,5,7,10,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step70266 : Forces 13 101 10 [1,3,0,0,0,0,5,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step127799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127800⟩, step127801⟩, step127802⟩, step127803⟩, True.intro⟩, True.intro⟩, step127804⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32773 : Forces 13 101 9 [1,3,0,0,0,0,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step70260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70261⟩, step70262⟩, step70263⟩, step70264⟩, True.intro⟩, True.intro⟩, step70265⟩, step70266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14568 : Forces 13 101 8 [1,3,0,0,0,0,5,7,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step32773
  decide +kernel

theorem step70267 : Forces 13 101 10 [1,3,0,0,0,0,5,0,7,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
