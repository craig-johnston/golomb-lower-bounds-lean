import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45893 : Forces 13 101 9 [3,1,0,5,0,0,6,0,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step45894 : Forces 13 101 9 [3,1,8,5,0,0,6,0,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4d11ca40a51852882942),(1,p 0xc98b5194c941c89e3148),(1,p 0xc98b5134c841c79a2948)] ?_
  decide +kernel

theorem step94158 : Forces 13 101 10 [3,1,0,5,8,0,6,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step94159 : Forces 13 101 10 [3,1,9,5,8,0,6,0,0,7,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step94160 : Forces 13 101 10 [3,1,0,5,8,9,6,0,0,7,0,2] [] Required := by
  refine priced 9998 [(333,p 0x3262d4659310714830941442083c718830c2),(667,p 0x19316a32a928388418420a2c518820c2)] ?_
  decide +kernel

theorem step94161 : Forces 13 101 10 [3,1,0,5,8,0,6,9,0,7,0,2] [] Required := by
  refine priced 10001 [(333,p 0x3262d464c4a05a4e4c8314418834618830c2),(334,p 0x3262d464c4a0524e4c831439882c518828c2),(333,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step94162 : Forces 13 101 10 [3,1,0,5,8,0,6,0,9,7,0,2] [] Required := by
  refine priced 9997 [(476,p 0x3262d4316932520e4c831441882c518828c2),(714,p 0x3262d431692a4a0e44731439882c518820c2),(239,p 0xb5ac318c)] ?_
  decide +kernel

theorem step158280 : Forces 13 101 11 [3,1,0,5,8,0,6,0,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step158281 : Forces 13 101 11 [3,1,10,5,8,0,6,0,0,7,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step158282 : Forces 13 101 11 [3,1,0,5,8,10,6,0,0,7,9,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step158283 : Forces 13 101 11 [3,1,0,5,8,0,6,10,0,7,9,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step158284 : Forces 13 101 11 [3,1,0,5,8,0,6,0,10,7,9,2] [] Required := by
  refine priced 10000 [(513,p 0x2e520e4c831439882c518828c2),(256,p 0x2a520e44731439882c518828c2),(513,p 0x2a4a0e447314398824418820c2)] ?_
  decide +kernel

theorem step94163 : Forces 13 101 10 [3,1,0,5,8,0,6,0,0,7,9,2] [] Required := by
  refine splitGap ?_ step158280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158281⟩, True.intro⟩, True.intro⟩, step158282⟩, True.intro⟩, step158283⟩, step158284⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45895 : Forces 13 101 9 [3,1,0,5,8,0,6,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step94158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94159⟩, True.intro⟩, True.intro⟩, step94160⟩, True.intro⟩, step94161⟩, step94162⟩, True.intro⟩, step94163⟩, True.intro⟩
  decide +kernel

theorem step94164 : Forces 13 101 10 [3,1,0,5,0,8,6,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step94165 : Forces 13 101 10 [3,1,9,5,0,8,6,0,0,7,0,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step94166 : Forces 13 101 10 [3,1,0,5,9,8,6,0,0,7,0,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step158285 : Forces 13 101 11 [3,1,0,5,0,8,6,9,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step158286 : Forces 13 101 11 [3,1,10,5,0,8,6,9,0,7,0,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step158287 : Forces 13 101 11 [3,1,0,5,10,8,6,9,0,7,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step158288 : Forces 13 101 11 [3,1,0,5,0,8,6,9,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step241693 : Forces 13 101 12 [3,1,0,5,0,8,6,9,0,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step241694 : Forces 13 101 12 [3,1,11,5,0,8,6,9,0,7,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step241695 : Forces 13 101 12 [3,1,0,5,11,8,6,9,0,7,10,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step241696 : Forces 13 101 12 [3,1,0,5,0,8,6,9,11,7,10,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step158289 : Forces 13 101 11 [3,1,0,5,0,8,6,9,0,7,10,2] [] Required := by
  refine splitGap ?_ step241693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241694⟩, True.intro⟩, step241695⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241696⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94167 : Forces 13 101 10 [3,1,0,5,0,8,6,9,0,7,0,2] [] Required := by
  refine splitGap ?_ step158285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158286⟩, True.intro⟩, step158287⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158288⟩, True.intro⟩, step158289⟩, True.intro⟩
  decide +kernel

theorem step94168 : Forces 13 101 10 [3,1,0,5,0,8,6,0,9,7,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step158290 : Forces 13 101 11 [3,1,0,5,0,8,6,0,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step158291 : Forces 13 101 11 [3,1,10,5,0,8,6,0,0,7,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step158292 : Forces 13 101 11 [3,1,0,5,10,8,6,0,0,7,9,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step158293 : Forces 13 101 11 [3,1,0,5,0,8,6,10,0,7,9,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step158294 : Forces 13 101 11 [3,1,0,5,0,8,6,0,10,7,9,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step94169 : Forces 13 101 10 [3,1,0,5,0,8,6,0,0,7,9,2] [] Required := by
  refine splitGap ?_ step158290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158291⟩, True.intro⟩, step158292⟩, True.intro⟩, True.intro⟩, step158293⟩, step158294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45896 : Forces 13 101 9 [3,1,0,5,0,8,6,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step94164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94165⟩, True.intro⟩, step94166⟩, True.intro⟩, True.intro⟩, step94167⟩, step94168⟩, True.intro⟩, step94169⟩, True.intro⟩
  decide +kernel

theorem step94170 : Forces 13 101 10 [3,1,0,5,0,0,6,8,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step94171 : Forces 13 101 10 [3,1,9,5,0,0,6,8,0,7,0,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step94172 : Forces 13 101 10 [3,1,0,5,9,0,6,8,0,7,0,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step158295 : Forces 13 101 11 [3,1,0,5,0,9,6,8,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step158296 : Forces 13 101 11 [3,1,10,5,0,9,6,8,0,7,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step158297 : Forces 13 101 11 [3,1,0,5,10,9,6,8,0,7,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step158298 : Forces 13 101 11 [3,1,0,5,0,9,6,8,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step241697 : Forces 13 101 12 [3,1,0,5,0,9,6,8,0,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step241698 : Forces 13 101 12 [3,1,11,5,0,9,6,8,0,7,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step241699 : Forces 13 101 12 [3,1,0,5,11,9,6,8,0,7,10,2] [] Required := by
  refine priced 9999 [(833,p 0xc96940a49c4a4c2c518828c2),(278,p 0x5ca4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step241700 : Forces 13 101 12 [3,1,0,5,0,9,6,8,11,7,10,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step158299 : Forces 13 101 11 [3,1,0,5,0,9,6,8,0,7,10,2] [] Required := by
  refine splitGap ?_ step241697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241698⟩, True.intro⟩, step241699⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241700⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94173 : Forces 13 101 10 [3,1,0,5,0,9,6,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step158295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158296⟩, True.intro⟩, step158297⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158298⟩, True.intro⟩, step158299⟩, True.intro⟩
  decide +kernel

theorem step94174 : Forces 13 101 10 [3,1,0,5,0,0,6,8,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step158300 : Forces 13 101 11 [3,1,0,5,0,0,6,8,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step158301 : Forces 13 101 11 [3,1,10,5,0,0,6,8,0,7,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step337213 : Forces 13 101 13 [3,1,0,5,10,0,6,8,0,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step337214 : Forces 13 101 13 [3,1,12,5,10,0,6,8,0,7,9,2] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step337215 : Forces 13 101 13 [3,1,0,5,10,12,6,8,0,7,9,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step337216 : Forces 13 101 13 [3,1,0,5,10,0,6,8,12,7,9,2] [] Required := by
  refine priced 8 [(1,p 0x44731439882c518820c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step241701 : Forces 13 101 12 [3,1,0,5,10,0,6,8,0,7,9,2] [] Required := by
  refine splitGap ?_ step337213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337214⟩, True.intro⟩, True.intro⟩, step337215⟩, True.intro⟩, True.intro⟩, step337216⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158302 : Forces 13 101 11 [3,1,0,5,10,0,6,8,0,7,9,2] [] Required := by
  refine advance 10 12 ?_ step241701
  decide +kernel

theorem step158303 : Forces 13 101 11 [3,1,0,5,0,10,6,8,0,7,9,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step158304 : Forces 13 101 11 [3,1,0,5,0,0,6,8,10,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step94175 : Forces 13 101 10 [3,1,0,5,0,0,6,8,0,7,9,2] [] Required := by
  refine splitGap ?_ step158300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158301⟩, True.intro⟩, step158302⟩, step158303⟩, True.intro⟩, True.intro⟩, step158304⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45897 : Forces 13 101 9 [3,1,0,5,0,0,6,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step94170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94171⟩, True.intro⟩, step94172⟩, step94173⟩, True.intro⟩, True.intro⟩, step94174⟩, True.intro⟩, step94175⟩, True.intro⟩
  decide +kernel

theorem step45898 : Forces 13 101 9 [3,1,0,5,0,0,6,0,8,7,0,2] [] Required := by
  refine priced 9999 [(345,p 0x64c5a862d264a41c99e39482c518828c2),(345,p 0x64c5a862d254a41c89e39482c518820c2),(689,p 0x64c5a862d254941c89e394824418820c2)] ?_
  decide +kernel

theorem step94176 : Forces 13 101 10 [3,1,0,5,0,0,6,0,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step94177 : Forces 13 101 10 [3,1,9,5,0,0,6,0,0,7,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step241702 : Forces 13 101 12 [3,1,0,5,9,0,6,0,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step241703 : Forces 13 101 12 [3,1,11,5,9,0,6,0,0,7,8,2] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step241704 : Forces 13 101 12 [3,1,0,5,9,11,6,0,0,7,8,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step241705 : Forces 13 101 12 [3,1,0,5,9,0,6,11,0,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step337217 : Forces 13 101 13 [3,1,0,5,9,0,6,0,11,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step337218 : Forces 13 101 13 [3,1,12,5,9,0,6,0,11,7,8,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step337219 : Forces 13 101 13 [3,1,0,5,9,12,6,0,11,7,8,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step337220 : Forces 13 101 13 [3,1,0,5,9,0,6,12,11,7,8,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step241706 : Forces 13 101 12 [3,1,0,5,9,0,6,0,11,7,8,2] [] Required := by
  refine splitGap ?_ step337217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337218⟩, True.intro⟩, True.intro⟩, step337219⟩, True.intro⟩, step337220⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158305 : Forces 13 101 11 [3,1,0,5,9,0,6,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step241702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241703⟩, True.intro⟩, True.intro⟩, step241704⟩, True.intro⟩, step241705⟩, step241706⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94178 : Forces 13 101 10 [3,1,0,5,9,0,6,0,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step158305
  decide +kernel

theorem step94179 : Forces 13 101 10 [3,1,0,5,0,9,6,0,0,7,8,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step94180 : Forces 13 101 10 [3,1,0,5,0,0,6,9,0,7,8,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step94181 : Forces 13 101 10 [3,1,0,5,0,0,6,0,9,7,8,2] [] Required := by
  refine priced 9999 [(345,p 0x64a41c99e39482c518828c2),(345,p 0x54a41c89e39482c518820c2),(689,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step45899 : Forces 13 101 9 [3,1,0,5,0,0,6,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step94176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94177⟩, True.intro⟩, step94178⟩, step94179⟩, True.intro⟩, step94180⟩, step94181⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20209 : Forces 13 101 8 [3,1,0,5,0,0,6,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step45893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45894⟩, True.intro⟩, step45895⟩, step45896⟩, True.intro⟩, step45897⟩, step45898⟩, True.intro⟩, step45899⟩, True.intro⟩
  decide +kernel

end Pure13L101
