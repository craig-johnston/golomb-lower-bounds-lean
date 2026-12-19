import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45900 : Forces 13 101 9 [3,1,0,5,0,0,6,0,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step45901 : Forces 13 101 9 [3,1,8,5,0,0,6,0,0,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step158306 : Forces 13 101 11 [3,1,0,5,8,0,6,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step158307 : Forces 13 101 11 [3,1,10,5,8,0,6,0,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step158308 : Forces 13 101 11 [3,1,0,5,8,10,6,0,0,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xcb2a928388418420a2c518828c2),(2,p 0xaa64210)] ?_
  decide +kernel

theorem step241707 : Forces 13 101 12 [3,1,0,5,8,0,6,10,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step241708 : Forces 13 101 12 [3,1,11,5,8,0,6,10,0,0,7,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step337221 : Forces 13 101 13 [3,1,0,5,8,11,6,10,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step337222 : Forces 13 101 13 [3,1,12,5,8,11,6,10,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step337223 : Forces 13 101 13 [3,1,0,5,8,11,6,10,12,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e2c518828c2)] ?_
  decide +kernel

theorem step337224 : Forces 13 101 13 [3,1,0,5,8,11,6,10,0,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step241709 : Forces 13 101 12 [3,1,0,5,8,11,6,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step337221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337223⟩, step337224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337225 : Forces 13 101 13 [3,1,0,5,8,0,6,10,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step337226 : Forces 13 101 13 [3,1,12,5,8,0,6,10,11,0,7,2] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step337227 : Forces 13 101 13 [3,1,0,5,8,12,6,10,11,0,7,2] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520528e2c518828c2),(370,p 0x64c52452902c518828c2)] ?_
  decide +kernel

theorem step337228 : Forces 13 101 13 [3,1,0,5,8,0,6,10,11,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step241710 : Forces 13 101 12 [3,1,0,5,8,0,6,10,11,0,7,2] [] Required := by
  refine splitGap ?_ step337225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337226⟩, True.intro⟩, True.intro⟩, step337227⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337229 : Forces 13 101 13 [3,1,0,5,8,0,6,10,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step337230 : Forces 13 101 13 [3,1,12,5,8,0,6,10,0,11,7,2] [] Required := by
  refine collision 1 4 9 11 18 ?_
  decide +kernel

theorem step337231 : Forces 13 101 13 [3,1,0,5,8,12,6,10,0,11,7,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step429709 : Forces 13 101 15 [3,1,0,5,8,0,6,10,12,11,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step429710 : Forces 13 101 15 [3,1,14,5,8,0,6,10,12,11,7,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step429711 : Forces 13 101 15 [3,1,0,5,8,14,6,10,12,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step397610 : Forces 13 101 14 [3,1,0,5,8,0,6,10,12,11,7,2] [] Required := by
  refine splitGap ?_ step429709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429710⟩, True.intro⟩, True.intro⟩, step429711⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337232 : Forces 13 101 13 [3,1,0,5,8,0,6,10,12,11,7,2] [] Required := by
  refine advance 3 5 ?_ step397610
  decide +kernel

theorem step241711 : Forces 13 101 12 [3,1,0,5,8,0,6,10,0,11,7,2] [] Required := by
  refine splitGap ?_ step337229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337230⟩, True.intro⟩, True.intro⟩, step337231⟩, True.intro⟩, True.intro⟩, step337232⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158309 : Forces 13 101 11 [3,1,0,5,8,0,6,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step241707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241708⟩, True.intro⟩, True.intro⟩, step241709⟩, True.intro⟩, True.intro⟩, step241710⟩, step241711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241712 : Forces 13 101 12 [3,1,0,5,8,0,6,0,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step241713 : Forces 13 101 12 [3,1,11,5,8,0,6,0,10,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step337233 : Forces 13 101 13 [3,1,0,5,8,11,6,0,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step337234 : Forces 13 101 13 [3,1,12,5,8,11,6,0,10,0,7,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step337235 : Forces 13 101 13 [3,1,0,5,8,11,6,12,10,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x64c52452902c518828c2),(2,p 0x5294)] ?_
  decide +kernel

theorem step337236 : Forces 13 101 13 [3,1,0,5,8,11,6,0,10,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step241714 : Forces 13 101 12 [3,1,0,5,8,11,6,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step337233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337235⟩, True.intro⟩, step337236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337237 : Forces 13 101 13 [3,1,0,5,8,0,6,11,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step337238 : Forces 13 101 13 [3,1,12,5,8,0,6,11,10,0,7,2] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step337239 : Forces 13 101 13 [3,1,0,5,8,12,6,11,10,0,7,2] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520528e2c518828c2),(370,p 0x64c52452902c518828c2)] ?_
  decide +kernel

theorem step337240 : Forces 13 101 13 [3,1,0,5,8,0,6,11,10,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step241715 : Forces 13 101 12 [3,1,0,5,8,0,6,11,10,0,7,2] [] Required := by
  refine splitGap ?_ step337237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337238⟩, True.intro⟩, True.intro⟩, step337239⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337241 : Forces 13 101 13 [3,1,0,5,8,0,6,0,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step337242 : Forces 13 101 13 [3,1,12,5,8,0,6,0,10,11,7,2] [] Required := by
  refine collision 1 4 9 11 18 ?_
  decide +kernel

theorem step337243 : Forces 13 101 13 [3,1,0,5,8,12,6,0,10,11,7,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step337244 : Forces 13 101 13 [3,1,0,5,8,0,6,12,10,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step241716 : Forces 13 101 12 [3,1,0,5,8,0,6,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step337241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337242⟩, True.intro⟩, True.intro⟩, step337243⟩, True.intro⟩, step337244⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158310 : Forces 13 101 11 [3,1,0,5,8,0,6,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step241712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241713⟩, True.intro⟩, True.intro⟩, step241714⟩, True.intro⟩, step241715⟩, True.intro⟩, step241716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241717 : Forces 13 101 12 [3,1,0,5,8,0,6,0,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step241718 : Forces 13 101 12 [3,1,11,5,8,0,6,0,0,10,7,2] [] Required := by
  refine collision 1 4 9 11 17 ?_
  decide +kernel

theorem step241719 : Forces 13 101 12 [3,1,0,5,8,11,6,0,0,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step241720 : Forces 13 101 12 [3,1,0,5,8,0,6,11,0,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step337245 : Forces 13 101 13 [3,1,0,5,8,0,6,0,11,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step337246 : Forces 13 101 13 [3,1,12,5,8,0,6,0,11,10,7,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step429712 : Forces 13 101 15 [3,1,0,5,8,12,6,0,11,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step429713 : Forces 13 101 15 [3,1,14,5,8,12,6,0,11,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step429714 : Forces 13 101 15 [3,1,0,5,8,12,6,14,11,10,7,2] [] Required := by
  refine collision 3 6 7 9 25 ?_
  decide +kernel

theorem step397611 : Forces 13 101 14 [3,1,0,5,8,12,6,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step429712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429713⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337247 : Forces 13 101 13 [3,1,0,5,8,12,6,0,11,10,7,2] [] Required := by
  refine advance 3 5 ?_ step397611
  decide +kernel

theorem step429715 : Forces 13 101 15 [3,1,0,5,8,0,6,12,11,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step429716 : Forces 13 101 15 [3,1,14,5,8,0,6,12,11,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step429717 : Forces 13 101 15 [3,1,0,5,8,14,6,12,11,10,7,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step397612 : Forces 13 101 14 [3,1,0,5,8,0,6,12,11,10,7,2] [] Required := by
  refine splitGap ?_ step429715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429716⟩, True.intro⟩, True.intro⟩, step429717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337248 : Forces 13 101 13 [3,1,0,5,8,0,6,12,11,10,7,2] [] Required := by
  refine advance 3 5 ?_ step397612
  decide +kernel

theorem step241721 : Forces 13 101 12 [3,1,0,5,8,0,6,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step337245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337246⟩, True.intro⟩, True.intro⟩, step337247⟩, True.intro⟩, step337248⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158311 : Forces 13 101 11 [3,1,0,5,8,0,6,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step241717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241718⟩, True.intro⟩, True.intro⟩, step241719⟩, True.intro⟩, step241720⟩, step241721⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94182 : Forces 13 101 10 [3,1,0,5,8,0,6,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step158306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158307⟩, True.intro⟩, True.intro⟩, step158308⟩, True.intro⟩, step158309⟩, step158310⟩, step158311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45902 : Forces 13 101 9 [3,1,0,5,8,0,6,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step94182
  decide +kernel

theorem step158312 : Forces 13 101 11 [3,1,0,5,0,8,6,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step158313 : Forces 13 101 11 [3,1,10,5,0,8,6,0,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step241722 : Forces 13 101 12 [3,1,0,5,10,8,6,0,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step241723 : Forces 13 101 12 [3,1,11,5,10,8,6,0,0,0,7,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step337249 : Forces 13 101 13 [3,1,0,5,10,8,6,11,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step337250 : Forces 13 101 13 [3,1,12,5,10,8,6,11,0,0,7,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step337251 : Forces 13 101 13 [3,1,0,5,10,8,6,11,12,0,7,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step397613 : Forces 13 101 14 [3,1,0,5,10,8,6,11,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step397614 : Forces 13 101 14 [3,1,13,5,10,8,6,11,0,12,7,2] [] Required := by
  refine collision 1 4 9 11 19 ?_
  decide +kernel

theorem step397615 : Forces 13 101 14 [3,1,0,5,10,8,6,11,13,12,7,2] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step337252 : Forces 13 101 13 [3,1,0,5,10,8,6,11,0,12,7,2] [] Required := by
  refine splitGap ?_ step397613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397614⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397615⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241724 : Forces 13 101 12 [3,1,0,5,10,8,6,11,0,0,7,2] [] Required := by
  refine splitGap ?_ step337249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337250⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337251⟩, step337252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337253 : Forces 13 101 13 [3,1,0,5,10,8,6,0,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step337254 : Forces 13 101 13 [3,1,12,5,10,8,6,0,11,0,7,2] [] Required := by
  refine collision 1 4 4 6 18 ?_
  decide +kernel

theorem step337255 : Forces 13 101 13 [3,1,0,5,10,8,6,12,11,0,7,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step337256 : Forces 13 101 13 [3,1,0,5,10,8,6,0,11,12,7,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step241725 : Forces 13 101 12 [3,1,0,5,10,8,6,0,11,0,7,2] [] Required := by
  refine splitGap ?_ step337253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337254⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337255⟩, True.intro⟩, step337256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241726 : Forces 13 101 12 [3,1,0,5,10,8,6,0,0,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step158314 : Forces 13 101 11 [3,1,0,5,10,8,6,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step241722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241723⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241724⟩, step241725⟩, step241726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241727 : Forces 13 101 12 [3,1,0,5,0,8,6,10,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step241728 : Forces 13 101 12 [3,1,11,5,0,8,6,10,0,0,7,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step241729 : Forces 13 101 12 [3,1,0,5,11,8,6,10,0,0,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step337257 : Forces 13 101 13 [3,1,0,5,0,8,6,10,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337258 : Forces 13 101 13 [3,1,12,5,0,8,6,10,11,0,7,2] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step397616 : Forces 13 101 14 [3,1,0,5,12,8,6,10,11,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397617 : Forces 13 101 14 [3,1,13,5,12,8,6,10,11,0,7,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step397618 : Forces 13 101 14 [3,1,0,5,12,8,6,10,11,13,7,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step337259 : Forces 13 101 13 [3,1,0,5,12,8,6,10,11,0,7,2] [] Required := by
  refine splitGap ?_ step397616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397617⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337260 : Forces 13 101 13 [3,1,0,5,0,8,6,10,11,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step241730 : Forces 13 101 12 [3,1,0,5,0,8,6,10,11,0,7,2] [] Required := by
  refine splitGap ?_ step337257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337258⟩, True.intro⟩, step337259⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337261 : Forces 13 101 13 [3,1,0,5,0,8,6,10,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step337262 : Forces 13 101 13 [3,1,12,5,0,8,6,10,0,11,7,2] [] Required := by
  refine collision 1 4 9 11 18 ?_
  decide +kernel

theorem step337263 : Forces 13 101 13 [3,1,0,5,12,8,6,10,0,11,7,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step397619 : Forces 13 101 14 [3,1,0,5,0,8,6,10,12,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step397620 : Forces 13 101 14 [3,1,13,5,0,8,6,10,12,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step397621 : Forces 13 101 14 [3,1,0,5,13,8,6,10,12,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step337264 : Forces 13 101 13 [3,1,0,5,0,8,6,10,12,11,7,2] [] Required := by
  refine splitGap ?_ step397619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397620⟩, True.intro⟩, step397621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241731 : Forces 13 101 12 [3,1,0,5,0,8,6,10,0,11,7,2] [] Required := by
  refine splitGap ?_ step337261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337262⟩, True.intro⟩, step337263⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337264⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158315 : Forces 13 101 11 [3,1,0,5,0,8,6,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step241727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241728⟩, True.intro⟩, step241729⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241730⟩, step241731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241732 : Forces 13 101 12 [3,1,0,5,0,8,6,0,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step241733 : Forces 13 101 12 [3,1,11,5,0,8,6,0,10,0,7,2] [] Required := by
  refine priced 8 [(1,p 0x193149264a0e21061e3148),(1,p 0x16a51321071a2948)] ?_
  decide +kernel

theorem step337265 : Forces 13 101 13 [3,1,0,5,11,8,6,0,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step337266 : Forces 13 101 13 [3,1,12,5,11,8,6,0,10,0,7,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step397622 : Forces 13 101 14 [3,1,0,5,11,8,6,12,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397623 : Forces 13 101 14 [3,1,13,5,11,8,6,12,10,0,7,2] [] Required := by
  refine collision 0 4 7 9 22 ?_
  decide +kernel

theorem step397624 : Forces 13 101 14 [3,1,0,5,11,8,6,12,10,13,7,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step337267 : Forces 13 101 13 [3,1,0,5,11,8,6,12,10,0,7,2] [] Required := by
  refine splitGap ?_ step397622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397623⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337268 : Forces 13 101 13 [3,1,0,5,11,8,6,0,10,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step241734 : Forces 13 101 12 [3,1,0,5,11,8,6,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step337265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337267⟩, True.intro⟩, step337268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337269 : Forces 13 101 13 [3,1,0,5,0,8,6,11,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337270 : Forces 13 101 13 [3,1,12,5,0,8,6,11,10,0,7,2] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step337271 : Forces 13 101 13 [3,1,0,5,12,8,6,11,10,0,7,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step337272 : Forces 13 101 13 [3,1,0,5,0,8,6,11,10,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step241735 : Forces 13 101 12 [3,1,0,5,0,8,6,11,10,0,7,2] [] Required := by
  refine splitGap ?_ step337269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337270⟩, True.intro⟩, step337271⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337273 : Forces 13 101 13 [3,1,0,5,0,8,6,0,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step337274 : Forces 13 101 13 [3,1,12,5,0,8,6,0,10,11,7,2] [] Required := by
  refine collision 1 4 9 11 18 ?_
  decide +kernel

theorem step337275 : Forces 13 101 13 [3,1,0,5,12,8,6,0,10,11,7,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step337276 : Forces 13 101 13 [3,1,0,5,0,8,6,12,10,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step241736 : Forces 13 101 12 [3,1,0,5,0,8,6,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step337273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337274⟩, True.intro⟩, step337275⟩, True.intro⟩, True.intro⟩, step337276⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158316 : Forces 13 101 11 [3,1,0,5,0,8,6,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step241732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241733⟩, True.intro⟩, step241734⟩, True.intro⟩, True.intro⟩, step241735⟩, True.intro⟩, step241736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241737 : Forces 13 101 12 [3,1,0,5,0,8,6,0,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step241738 : Forces 13 101 12 [3,1,11,5,0,8,6,0,0,10,7,2] [] Required := by
  refine collision 1 4 9 11 17 ?_
  decide +kernel

theorem step241739 : Forces 13 101 12 [3,1,0,5,11,8,6,0,0,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step241740 : Forces 13 101 12 [3,1,0,5,0,8,6,11,0,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step337277 : Forces 13 101 13 [3,1,0,5,0,8,6,0,11,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step337278 : Forces 13 101 13 [3,1,12,5,0,8,6,0,11,10,7,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step337279 : Forces 13 101 13 [3,1,0,5,12,8,6,0,11,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step397625 : Forces 13 101 14 [3,1,0,5,0,8,6,12,11,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step397626 : Forces 13 101 14 [3,1,13,5,0,8,6,12,11,10,7,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step397627 : Forces 13 101 14 [3,1,0,5,13,8,6,12,11,10,7,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step337280 : Forces 13 101 13 [3,1,0,5,0,8,6,12,11,10,7,2] [] Required := by
  refine splitGap ?_ step397625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397626⟩, True.intro⟩, step397627⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241741 : Forces 13 101 12 [3,1,0,5,0,8,6,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step337277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337278⟩, True.intro⟩, step337279⟩, True.intro⟩, True.intro⟩, step337280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158317 : Forces 13 101 11 [3,1,0,5,0,8,6,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step241737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241738⟩, True.intro⟩, step241739⟩, True.intro⟩, True.intro⟩, step241740⟩, step241741⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94183 : Forces 13 101 10 [3,1,0,5,0,8,6,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step158312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158313⟩, True.intro⟩, step158314⟩, True.intro⟩, True.intro⟩, step158315⟩, step158316⟩, step158317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45903 : Forces 13 101 9 [3,1,0,5,0,8,6,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step94183
  decide +kernel

theorem step158318 : Forces 13 101 11 [3,1,0,5,0,0,6,8,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step158319 : Forces 13 101 11 [3,1,10,5,0,0,6,8,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step241742 : Forces 13 101 12 [3,1,0,5,10,0,6,8,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step241743 : Forces 13 101 12 [3,1,11,5,10,0,6,8,0,0,7,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step337281 : Forces 13 101 13 [3,1,0,5,10,11,6,8,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step337282 : Forces 13 101 13 [3,1,12,5,10,11,6,8,0,0,7,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step337283 : Forces 13 101 13 [3,1,0,5,10,11,6,8,12,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step337284 : Forces 13 101 13 [3,1,0,5,10,11,6,8,0,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step241744 : Forces 13 101 12 [3,1,0,5,10,11,6,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step337281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337282⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337283⟩, step337284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337285 : Forces 13 101 13 [3,1,0,5,10,0,6,8,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step337286 : Forces 13 101 13 [3,1,12,5,10,0,6,8,11,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step337287 : Forces 13 101 13 [3,1,0,5,10,12,6,8,11,0,7,2] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520528e2c518828c2),(370,p 0x64c52452902c518828c2)] ?_
  decide +kernel

theorem step337288 : Forces 13 101 13 [3,1,0,5,10,0,6,8,11,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step241745 : Forces 13 101 12 [3,1,0,5,10,0,6,8,11,0,7,2] [] Required := by
  refine splitGap ?_ step337285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337286⟩, True.intro⟩, True.intro⟩, step337287⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337289 : Forces 13 101 13 [3,1,0,5,10,0,6,8,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step337290 : Forces 13 101 13 [3,1,12,5,10,0,6,8,0,11,7,2] [] Required := by
  refine collision 1 4 9 11 18 ?_
  decide +kernel

theorem step337291 : Forces 13 101 13 [3,1,0,5,10,12,6,8,0,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step337292 : Forces 13 101 13 [3,1,0,5,10,0,6,8,12,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step241746 : Forces 13 101 12 [3,1,0,5,10,0,6,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step337289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337290⟩, True.intro⟩, True.intro⟩, step337291⟩, True.intro⟩, True.intro⟩, step337292⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158320 : Forces 13 101 11 [3,1,0,5,10,0,6,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step241742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241743⟩, True.intro⟩, True.intro⟩, step241744⟩, True.intro⟩, True.intro⟩, step241745⟩, step241746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241747 : Forces 13 101 12 [3,1,0,5,0,10,6,8,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step241748 : Forces 13 101 12 [3,1,11,5,0,10,6,8,0,0,7,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step241749 : Forces 13 101 12 [3,1,0,5,11,10,6,8,0,0,7,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step337293 : Forces 13 101 13 [3,1,0,5,0,10,6,8,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337294 : Forces 13 101 13 [3,1,12,5,0,10,6,8,11,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step397628 : Forces 13 101 14 [3,1,0,5,12,10,6,8,11,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397629 : Forces 13 101 14 [3,1,13,5,12,10,6,8,11,0,7,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step397630 : Forces 13 101 14 [3,1,0,5,12,10,6,8,11,13,7,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step337295 : Forces 13 101 13 [3,1,0,5,12,10,6,8,11,0,7,2] [] Required := by
  refine splitGap ?_ step397628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397629⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337296 : Forces 13 101 13 [3,1,0,5,0,10,6,8,11,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step241750 : Forces 13 101 12 [3,1,0,5,0,10,6,8,11,0,7,2] [] Required := by
  refine splitGap ?_ step337293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337294⟩, True.intro⟩, step337295⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337297 : Forces 13 101 13 [3,1,0,5,0,10,6,8,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step337298 : Forces 13 101 13 [3,1,12,5,0,10,6,8,0,11,7,2] [] Required := by
  refine collision 1 4 9 11 18 ?_
  decide +kernel

theorem step397631 : Forces 13 101 14 [3,1,0,5,12,10,6,8,0,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step397632 : Forces 13 101 14 [3,1,13,5,12,10,6,8,0,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step397633 : Forces 13 101 14 [3,1,0,5,12,10,6,8,13,11,7,2] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step337299 : Forces 13 101 13 [3,1,0,5,12,10,6,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step397631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397632⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397633⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337300 : Forces 13 101 13 [3,1,0,5,0,10,6,8,12,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step241751 : Forces 13 101 12 [3,1,0,5,0,10,6,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step337297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337298⟩, True.intro⟩, step337299⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337300⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158321 : Forces 13 101 11 [3,1,0,5,0,10,6,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step241747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241748⟩, True.intro⟩, step241749⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241750⟩, step241751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241752 : Forces 13 101 12 [3,1,0,5,0,0,6,8,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step241753 : Forces 13 101 12 [3,1,11,5,0,0,6,8,10,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a4913c52902946),(1,p 0xc94a4913c52902946)] ?_
  decide +kernel

theorem step337301 : Forces 13 101 13 [3,1,0,5,11,0,6,8,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step337302 : Forces 13 101 13 [3,1,12,5,11,0,6,8,10,0,7,2] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step337303 : Forces 13 101 13 [3,1,0,5,11,12,6,8,10,0,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step337304 : Forces 13 101 13 [3,1,0,5,11,0,6,8,10,12,7,2] [] Required := by
  refine priced 100 [(1,p 0x4c831441883c718828c2),(8,p 0x4c831439882c518828c2),(1,p 0x44831439882c518828c2),(1,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step241754 : Forces 13 101 12 [3,1,0,5,11,0,6,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step337301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337302⟩, True.intro⟩, True.intro⟩, step337303⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337305 : Forces 13 101 13 [3,1,0,5,0,11,6,8,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337306 : Forces 13 101 13 [3,1,12,5,0,11,6,8,10,0,7,2] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step337307 : Forces 13 101 13 [3,1,0,5,12,11,6,8,10,0,7,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step397634 : Forces 13 101 14 [3,1,0,5,0,11,6,8,10,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step397635 : Forces 13 101 14 [3,1,13,5,0,11,6,8,10,12,7,2] [] Required := by
  refine collision 1 4 9 11 19 ?_
  decide +kernel

theorem step397636 : Forces 13 101 14 [3,1,0,5,13,11,6,8,10,12,7,2] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step337308 : Forces 13 101 13 [3,1,0,5,0,11,6,8,10,12,7,2] [] Required := by
  refine splitGap ?_ step397634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397635⟩, True.intro⟩, step397636⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241755 : Forces 13 101 12 [3,1,0,5,0,11,6,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step337305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337306⟩, True.intro⟩, step337307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241756 : Forces 13 101 12 [3,1,0,5,0,0,6,8,10,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step158322 : Forces 13 101 11 [3,1,0,5,0,0,6,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step241752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241753⟩, True.intro⟩, step241754⟩, step241755⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241757 : Forces 13 101 12 [3,1,0,5,0,0,6,8,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step241758 : Forces 13 101 12 [3,1,11,5,0,0,6,8,0,10,7,2] [] Required := by
  refine collision 1 4 9 11 17 ?_
  decide +kernel

theorem step337309 : Forces 13 101 13 [3,1,0,5,11,0,6,8,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step337310 : Forces 13 101 13 [3,1,12,5,11,0,6,8,0,10,7,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step397637 : Forces 13 101 14 [3,1,0,5,11,12,6,8,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step397638 : Forces 13 101 14 [3,1,13,5,11,12,6,8,0,10,7,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step397639 : Forces 13 101 14 [3,1,0,5,11,12,6,8,13,10,7,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step337311 : Forces 13 101 13 [3,1,0,5,11,12,6,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step397637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397638⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397639⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337312 : Forces 13 101 13 [3,1,0,5,11,0,6,8,12,10,7,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step241759 : Forces 13 101 12 [3,1,0,5,11,0,6,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step337309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337310⟩, True.intro⟩, True.intro⟩, step337311⟩, True.intro⟩, True.intro⟩, step337312⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241760 : Forces 13 101 12 [3,1,0,5,0,11,6,8,0,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step241761 : Forces 13 101 12 [3,1,0,5,0,0,6,8,11,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step158323 : Forces 13 101 11 [3,1,0,5,0,0,6,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step241757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241758⟩, True.intro⟩, step241759⟩, step241760⟩, True.intro⟩, True.intro⟩, step241761⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94184 : Forces 13 101 10 [3,1,0,5,0,0,6,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step158318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158319⟩, True.intro⟩, step158320⟩, step158321⟩, True.intro⟩, True.intro⟩, step158322⟩, step158323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45904 : Forces 13 101 9 [3,1,0,5,0,0,6,8,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step94184
  decide +kernel

theorem step158324 : Forces 13 101 11 [3,1,0,5,0,0,6,0,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step158325 : Forces 13 101 11 [3,1,10,5,0,0,6,0,8,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step241762 : Forces 13 101 12 [3,1,0,5,10,0,6,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step241763 : Forces 13 101 12 [3,1,11,5,10,0,6,0,8,0,7,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step337313 : Forces 13 101 13 [3,1,0,5,10,11,6,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step337314 : Forces 13 101 13 [3,1,12,5,10,11,6,0,8,0,7,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step337315 : Forces 13 101 13 [3,1,0,5,10,11,6,12,8,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step337316 : Forces 13 101 13 [3,1,0,5,10,11,6,0,8,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step241764 : Forces 13 101 12 [3,1,0,5,10,11,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step337313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337314⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337315⟩, True.intro⟩, step337316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337317 : Forces 13 101 13 [3,1,0,5,10,0,6,11,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step337318 : Forces 13 101 13 [3,1,12,5,10,0,6,11,8,0,7,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step397640 : Forces 13 101 14 [3,1,0,5,10,12,6,11,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397641 : Forces 13 101 14 [3,1,13,5,10,12,6,11,8,0,7,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step397642 : Forces 13 101 14 [3,1,0,5,10,12,6,11,8,13,7,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step337319 : Forces 13 101 13 [3,1,0,5,10,12,6,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step397640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337320 : Forces 13 101 13 [3,1,0,5,10,0,6,11,8,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step241765 : Forces 13 101 12 [3,1,0,5,10,0,6,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step337317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337318⟩, True.intro⟩, True.intro⟩, step337319⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337321 : Forces 13 101 13 [3,1,0,5,10,0,6,0,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step337322 : Forces 13 101 13 [3,1,12,5,10,0,6,0,8,11,7,2] [] Required := by
  refine collision 1 4 9 11 18 ?_
  decide +kernel

theorem step337323 : Forces 13 101 13 [3,1,0,5,10,12,6,0,8,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step337324 : Forces 13 101 13 [3,1,0,5,10,0,6,12,8,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step241766 : Forces 13 101 12 [3,1,0,5,10,0,6,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step337321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337322⟩, True.intro⟩, True.intro⟩, step337323⟩, True.intro⟩, step337324⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158326 : Forces 13 101 11 [3,1,0,5,10,0,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step241762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241763⟩, True.intro⟩, True.intro⟩, step241764⟩, True.intro⟩, step241765⟩, True.intro⟩, step241766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241767 : Forces 13 101 12 [3,1,0,5,0,10,6,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step241768 : Forces 13 101 12 [3,1,11,5,0,10,6,0,8,0,7,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step241769 : Forces 13 101 12 [3,1,0,5,11,10,6,0,8,0,7,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step337325 : Forces 13 101 13 [3,1,0,5,0,10,6,11,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337326 : Forces 13 101 13 [3,1,12,5,0,10,6,11,8,0,7,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step337327 : Forces 13 101 13 [3,1,0,5,12,10,6,11,8,0,7,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step337328 : Forces 13 101 13 [3,1,0,5,0,10,6,11,8,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step241770 : Forces 13 101 12 [3,1,0,5,0,10,6,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step337325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337326⟩, True.intro⟩, step337327⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337329 : Forces 13 101 13 [3,1,0,5,0,10,6,0,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step337330 : Forces 13 101 13 [3,1,12,5,0,10,6,0,8,11,7,2] [] Required := by
  refine collision 1 4 9 11 18 ?_
  decide +kernel

theorem step337331 : Forces 13 101 13 [3,1,0,5,12,10,6,0,8,11,7,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step337332 : Forces 13 101 13 [3,1,0,5,0,10,6,12,8,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step241771 : Forces 13 101 12 [3,1,0,5,0,10,6,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step337329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337330⟩, True.intro⟩, step337331⟩, True.intro⟩, True.intro⟩, step337332⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158327 : Forces 13 101 11 [3,1,0,5,0,10,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step241767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241768⟩, True.intro⟩, step241769⟩, True.intro⟩, True.intro⟩, step241770⟩, True.intro⟩, step241771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241772 : Forces 13 101 12 [3,1,0,5,0,0,6,10,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step241773 : Forces 13 101 12 [3,1,11,5,0,0,6,10,8,0,7,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step241774 : Forces 13 101 12 [3,1,0,5,11,0,6,10,8,0,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step337333 : Forces 13 101 13 [3,1,0,5,0,11,6,10,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337334 : Forces 13 101 13 [3,1,12,5,0,11,6,10,8,0,7,2] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step337335 : Forces 13 101 13 [3,1,0,5,12,11,6,10,8,0,7,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step337336 : Forces 13 101 13 [3,1,0,5,0,11,6,10,8,12,7,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step241775 : Forces 13 101 12 [3,1,0,5,0,11,6,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step337333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337334⟩, True.intro⟩, step337335⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241776 : Forces 13 101 12 [3,1,0,5,0,0,6,10,8,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step158328 : Forces 13 101 11 [3,1,0,5,0,0,6,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step241772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241773⟩, True.intro⟩, step241774⟩, step241775⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241777 : Forces 13 101 12 [3,1,0,5,0,0,6,0,8,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step241778 : Forces 13 101 12 [3,1,11,5,0,0,6,0,8,10,7,2] [] Required := by
  refine collision 1 4 9 11 17 ?_
  decide +kernel

theorem step337337 : Forces 13 101 13 [3,1,0,5,11,0,6,0,8,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step337338 : Forces 13 101 13 [3,1,12,5,11,0,6,0,8,10,7,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step337339 : Forces 13 101 13 [3,1,0,5,11,12,6,0,8,10,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step337340 : Forces 13 101 13 [3,1,0,5,11,0,6,12,8,10,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step241779 : Forces 13 101 12 [3,1,0,5,11,0,6,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step337337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337338⟩, True.intro⟩, True.intro⟩, step337339⟩, True.intro⟩, step337340⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241780 : Forces 13 101 12 [3,1,0,5,0,11,6,0,8,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step241781 : Forces 13 101 12 [3,1,0,5,0,0,6,11,8,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step158329 : Forces 13 101 11 [3,1,0,5,0,0,6,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step241777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241778⟩, True.intro⟩, step241779⟩, step241780⟩, True.intro⟩, step241781⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94185 : Forces 13 101 10 [3,1,0,5,0,0,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step158324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158325⟩, True.intro⟩, step158326⟩, step158327⟩, True.intro⟩, step158328⟩, True.intro⟩, step158329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45905 : Forces 13 101 9 [3,1,0,5,0,0,6,0,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step94185
  decide +kernel

theorem step158330 : Forces 13 101 11 [3,1,0,5,0,0,6,0,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step158331 : Forces 13 101 11 [3,1,10,5,0,0,6,0,0,8,7,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step158332 : Forces 13 101 11 [3,1,0,5,10,0,6,0,0,8,7,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step241782 : Forces 13 101 12 [3,1,0,5,0,10,6,0,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step241783 : Forces 13 101 12 [3,1,11,5,0,10,6,0,0,8,7,2] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step241784 : Forces 13 101 12 [3,1,0,5,11,10,6,0,0,8,7,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step241785 : Forces 13 101 12 [3,1,0,5,0,10,6,11,0,8,7,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step337341 : Forces 13 101 13 [3,1,0,5,0,10,6,0,11,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step337342 : Forces 13 101 13 [3,1,12,5,0,10,6,0,11,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step337343 : Forces 13 101 13 [3,1,0,5,12,10,6,0,11,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step337344 : Forces 13 101 13 [3,1,0,5,0,10,6,12,11,8,7,2] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step241786 : Forces 13 101 12 [3,1,0,5,0,10,6,0,11,8,7,2] [] Required := by
  refine splitGap ?_ step337341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337342⟩, True.intro⟩, step337343⟩, True.intro⟩, True.intro⟩, step337344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158333 : Forces 13 101 11 [3,1,0,5,0,10,6,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step241782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241783⟩, True.intro⟩, step241784⟩, True.intro⟩, True.intro⟩, step241785⟩, step241786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241787 : Forces 13 101 12 [3,1,0,5,0,0,6,10,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step241788 : Forces 13 101 12 [3,1,11,5,0,0,6,10,0,8,7,2] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step241789 : Forces 13 101 12 [3,1,0,5,11,0,6,10,0,8,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step241790 : Forces 13 101 12 [3,1,0,5,0,11,6,10,0,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step241791 : Forces 13 101 12 [3,1,0,5,0,0,6,10,11,8,7,2] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step158334 : Forces 13 101 11 [3,1,0,5,0,0,6,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step241787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241788⟩, True.intro⟩, step241789⟩, step241790⟩, True.intro⟩, True.intro⟩, step241791⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241792 : Forces 13 101 12 [3,1,0,5,0,0,6,0,10,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step241793 : Forces 13 101 12 [3,1,11,5,0,0,6,0,10,8,7,2] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step337345 : Forces 13 101 13 [3,1,0,5,11,0,6,0,10,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step337346 : Forces 13 101 13 [3,1,12,5,11,0,6,0,10,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step337347 : Forces 13 101 13 [3,1,0,5,11,12,6,0,10,8,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step337348 : Forces 13 101 13 [3,1,0,5,11,0,6,12,10,8,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step241794 : Forces 13 101 12 [3,1,0,5,11,0,6,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step337345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337346⟩, True.intro⟩, True.intro⟩, step337347⟩, True.intro⟩, step337348⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241795 : Forces 13 101 12 [3,1,0,5,0,11,6,0,10,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step241796 : Forces 13 101 12 [3,1,0,5,0,0,6,11,10,8,7,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step158335 : Forces 13 101 11 [3,1,0,5,0,0,6,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step241792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241793⟩, True.intro⟩, step241794⟩, step241795⟩, True.intro⟩, step241796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94186 : Forces 13 101 10 [3,1,0,5,0,0,6,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step158330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158331⟩, True.intro⟩, step158332⟩, step158333⟩, True.intro⟩, step158334⟩, step158335⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45906 : Forces 13 101 9 [3,1,0,5,0,0,6,0,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step94186
  decide +kernel

theorem step20210 : Forces 13 101 8 [3,1,0,5,0,0,6,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step45900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45901⟩, True.intro⟩, step45902⟩, step45903⟩, True.intro⟩, step45904⟩, step45905⟩, step45906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20211 : Forces 13 101 8 [3,1,0,5,0,0,0,6,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x196593128269a239482c518828c2),(1,p 0x1965925282689e314824418820c2),(1,p 0x1965325282279a29481c318818c2)] ?_
  decide +kernel

theorem step20212 : Forces 13 101 8 [3,1,7,5,0,0,0,6,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2c9894134d11ca40a51852882942),(1,p 0x1965925282689e3148),(1,p 0x1965325282279a2948)] ?_
  decide +kernel

theorem step20213 : Forces 13 101 8 [3,1,0,5,7,0,0,6,0,0,0,2] [] Required := by
  refine priced 20 [(1,p 0xcb2c9894154c8314418834618828c2),(1,p 0xcb2c98941344831439882c518828c2),(1,p 0x64a52839ce)] ?_
  decide +kernel

end Pure13L101
