import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33340 : Forces 13 101 9 [1,3,6,0,7,0,0,0,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5196534c831478a41852082902),(1,p 0xc98b5194d344731468841842082102),(1,p 0xc98b5134d13c63142908)] ?_
  decide +kernel

theorem step33341 : Forces 13 101 9 [1,3,6,8,7,0,0,0,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b5196534c83143988),(1,p 0xc98b5194d34473143188),(1,p 0x64c5a89a689e318a)] ?_
  decide +kernel

theorem step205044 : Forces 13 101 12 [1,3,6,0,7,8,0,0,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839478a41852082902),(1,p 0x64c5a8ca6990730739468841842082102),(1,p 0x3262d44d34473982908)] ?_
  decide +kernel

theorem step205045 : Forces 13 101 12 [1,3,6,11,7,8,0,0,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c8),(1,p 0x3262d46534c839839ca),(1,p 0x19316a269a239cc)] ?_
  decide +kernel

theorem step296166 : Forces 13 101 13 [1,3,6,0,7,8,11,0,0,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d4659250712830841478a41852082902),(1,p 0x19316a32992838841868841842082102),(1,p 0xc98b5134c841c2908)] ?_
  decide +kernel

theorem step296167 : Forces 13 101 13 [1,3,6,12,7,8,11,0,0,5,0,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step373445 : Forces 13 101 14 [1,3,6,0,7,8,11,12,0,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step373446 : Forces 13 101 14 [1,3,6,13,7,8,11,12,0,5,0,2] [] Required := by
  refine collision 0 4 6 8 23 ?_
  decide +kernel

theorem step416309 : Forces 13 101 15 [1,3,6,0,7,8,11,12,13,5,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step416310 : Forces 13 101 15 [1,3,6,14,7,8,11,12,13,5,0,2] [] Required := by
  refine collision 1 5 7 10 30 ?_
  decide +kernel

theorem step416311 : Forces 13 101 15 [1,3,6,0,7,8,11,12,13,5,14,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step373447 : Forces 13 101 14 [1,3,6,0,7,8,11,12,13,5,0,2] [] Required := by
  refine splitGap ?_ step416309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416310⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416311⟩, True.intro⟩
  decide +kernel

theorem step373448 : Forces 13 101 14 [1,3,6,0,7,8,11,12,0,5,13,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step296168 : Forces 13 101 13 [1,3,6,0,7,8,11,12,0,5,0,2] [] Required := by
  refine splitGap ?_ step373445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373446⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373447⟩, True.intro⟩, step373448⟩, True.intro⟩
  decide +kernel

theorem step296169 : Forces 13 101 13 [1,3,6,0,7,8,11,0,12,5,0,2] [] Required := by
  refine priced 9999 [(952,p 0xc98b50c5a4a92838841868a41852082902),(1429,p 0xc96b5084202108)] ?_
  decide +kernel

theorem step296170 : Forces 13 101 13 [1,3,6,0,7,8,11,0,0,5,12,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step205046 : Forces 13 101 12 [1,3,6,0,7,8,11,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step296166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step296167⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296168⟩, step296169⟩, True.intro⟩, step296170⟩, True.intro⟩
  decide +kernel

theorem step296171 : Forces 13 101 13 [1,3,6,0,7,8,0,11,0,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step296172 : Forces 13 101 13 [1,3,6,12,7,8,0,11,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step373449 : Forces 13 101 14 [1,3,6,0,7,8,12,11,0,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step373450 : Forces 13 101 14 [1,3,6,13,7,8,12,11,0,5,0,2] [] Required := by
  refine collision 0 4 6 8 23 ?_
  decide +kernel

theorem step416312 : Forces 13 101 15 [1,3,6,0,7,8,12,11,13,5,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step416313 : Forces 13 101 15 [1,3,6,14,7,8,12,11,13,5,0,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step449713 : Forces 13 101 18 [1,3,6,0,7,8,12,11,13,5,14,2] [17] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step449714 : Forces 13 101 18 [1,3,6,17,7,8,12,11,13,5,14,2] [] Required := by
  refine collision 0 5 8 12 34 ?_
  decide +kernel

theorem step446157 : Forces 13 101 17 [1,3,6,0,7,8,12,11,13,5,14,2] [] Required := by
  refine splitGap ?_ step449713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437269 : Forces 13 101 16 [1,3,6,0,7,8,12,11,13,5,14,2] [] Required := by
  refine advance 10 12 ?_ step446157
  decide +kernel

theorem step416314 : Forces 13 101 15 [1,3,6,0,7,8,12,11,13,5,14,2] [] Required := by
  refine advance 4 6 ?_ step437269
  decide +kernel

theorem step373451 : Forces 13 101 14 [1,3,6,0,7,8,12,11,13,5,0,2] [] Required := by
  refine splitGap ?_ step416312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416313⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416314⟩, True.intro⟩
  decide +kernel

theorem step373452 : Forces 13 101 14 [1,3,6,0,7,8,12,11,0,5,13,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step296173 : Forces 13 101 13 [1,3,6,0,7,8,12,11,0,5,0,2] [] Required := by
  refine splitGap ?_ step373449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373450⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373451⟩, True.intro⟩, step373452⟩, True.intro⟩
  decide +kernel

theorem step373453 : Forces 13 101 14 [1,3,6,0,7,8,0,11,12,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0992730839478a41852082902),(1,p 0xc98b50c5a4990730739468841842082102),(1,p 0x3262d44473982908)] ?_
  decide +kernel

theorem step373454 : Forces 13 101 14 [1,3,6,13,7,8,0,11,12,5,0,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step373455 : Forces 13 101 14 [1,3,6,0,7,8,13,11,12,5,0,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step373456 : Forces 13 101 14 [1,3,6,0,7,8,0,11,12,5,13,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step296174 : Forces 13 101 13 [1,3,6,0,7,8,0,11,12,5,0,2] [] Required := by
  refine splitGap ?_ step373453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373454⟩, True.intro⟩, True.intro⟩, step373455⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373456⟩, True.intro⟩
  decide +kernel

theorem step296175 : Forces 13 101 13 [1,3,6,0,7,8,0,11,0,5,12,2] [] Required := by
  refine priced 9998 [(833,p 0x64a4a0890730739468a41852082902),(2500,p 0x14948739c2108)] ?_
  decide +kernel

theorem step205047 : Forces 13 101 12 [1,3,6,0,7,8,0,11,0,5,0,2] [] Required := by
  refine splitGap ?_ step296171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step296172⟩, True.intro⟩, True.intro⟩, step296173⟩, True.intro⟩, step296174⟩, True.intro⟩, step296175⟩, True.intro⟩
  decide +kernel

theorem step205048 : Forces 13 101 12 [1,3,6,0,7,8,0,0,11,5,0,2] [] Required := by
  refine priced 10000 [(1111,p 0x3262d431692a990730739468a41852082902),(1667,p 0x316b2239ce),(1666,p 0x2239ce)] ?_
  decide +kernel

theorem step205049 : Forces 13 101 12 [1,3,6,0,7,8,0,0,0,5,11,2] [] Required := by
  refine priced 10 [(1,p 0xaa688e730739458841842082102),(1,p 0x5533c739858841842082102),(4,p 0x9a239ce)] ?_
  decide +kernel

theorem step129952 : Forces 13 101 11 [1,3,6,0,7,8,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step205044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step205045⟩, True.intro⟩, True.intro⟩, step205046⟩, step205047⟩, step205048⟩, True.intro⟩, step205049⟩, True.intro⟩
  decide +kernel

theorem step71642 : Forces 13 101 10 [1,3,6,0,7,8,0,0,0,5,0,2] [] Required := by
  refine advance 0 3 ?_ step129952
  decide +kernel

theorem step33342 : Forces 13 101 9 [1,3,6,0,7,8,0,0,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step71642
  decide +kernel

theorem step205050 : Forces 13 101 12 [1,3,6,0,7,0,8,0,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step205051 : Forces 13 101 12 [1,3,6,11,7,0,8,0,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step296176 : Forces 13 101 13 [1,3,6,0,7,11,8,0,0,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d4659250712830841478a41852082902),(1,p 0x19316a32992838841868841842082102),(1,p 0xc98b5134c841c2908)] ?_
  decide +kernel

theorem step296177 : Forces 13 101 13 [1,3,6,12,7,11,8,0,0,5,0,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step373457 : Forces 13 101 14 [1,3,6,0,7,11,8,12,0,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step373458 : Forces 13 101 14 [1,3,6,13,7,11,8,12,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step373459 : Forces 13 101 14 [1,3,6,0,7,11,8,12,13,5,0,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step373460 : Forces 13 101 14 [1,3,6,0,7,11,8,12,0,5,13,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step296178 : Forces 13 101 13 [1,3,6,0,7,11,8,12,0,5,0,2] [] Required := by
  refine splitGap ?_ step373457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373458⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373459⟩, True.intro⟩, step373460⟩, True.intro⟩
  decide +kernel

theorem step373461 : Forces 13 101 14 [1,3,6,0,7,11,8,0,12,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step373462 : Forces 13 101 14 [1,3,6,13,7,11,8,0,12,5,0,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step416315 : Forces 13 101 15 [1,3,6,0,7,11,8,13,12,5,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step416316 : Forces 13 101 15 [1,3,6,14,7,11,8,13,12,5,0,2] [] Required := by
  refine collision 1 5 7 10 30 ?_
  decide +kernel

theorem step416317 : Forces 13 101 15 [1,3,6,0,7,11,8,13,12,5,14,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step373463 : Forces 13 101 14 [1,3,6,0,7,11,8,13,12,5,0,2] [] Required := by
  refine splitGap ?_ step416315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416316⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416317⟩, True.intro⟩
  decide +kernel

theorem step373464 : Forces 13 101 14 [1,3,6,0,7,11,8,0,12,5,13,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step296179 : Forces 13 101 13 [1,3,6,0,7,11,8,0,12,5,0,2] [] Required := by
  refine splitGap ?_ step373461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373462⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373463⟩, True.intro⟩, True.intro⟩, step373464⟩, True.intro⟩
  decide +kernel

theorem step296180 : Forces 13 101 13 [1,3,6,0,7,11,8,0,0,5,12,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step205052 : Forces 13 101 12 [1,3,6,0,7,11,8,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step296176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step296177⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296178⟩, step296179⟩, True.intro⟩, step296180⟩, True.intro⟩
  decide +kernel

theorem step296181 : Forces 13 101 13 [1,3,6,0,7,0,8,11,0,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step296182 : Forces 13 101 13 [1,3,6,12,7,0,8,11,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step296183 : Forces 13 101 13 [1,3,6,0,7,12,8,11,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step296184 : Forces 13 101 13 [1,3,6,0,7,0,8,11,12,5,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d244731468a41852082902),(3,p 0xb5ac318c)] ?_
  decide +kernel

theorem step296185 : Forces 13 101 13 [1,3,6,0,7,0,8,11,0,5,12,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step205053 : Forces 13 101 12 [1,3,6,0,7,0,8,11,0,5,0,2] [] Required := by
  refine splitGap ?_ step296181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step296182⟩, True.intro⟩, step296183⟩, True.intro⟩, True.intro⟩, step296184⟩, True.intro⟩, step296185⟩, True.intro⟩
  decide +kernel

theorem step296186 : Forces 13 101 13 [1,3,6,0,7,0,8,0,11,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step296187 : Forces 13 101 13 [1,3,6,12,7,0,8,0,11,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step373465 : Forces 13 101 14 [1,3,6,0,7,12,8,0,11,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step373466 : Forces 13 101 14 [1,3,6,13,7,12,8,0,11,5,0,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step373467 : Forces 13 101 14 [1,3,6,0,7,12,8,13,11,5,0,2] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a468a41852082902),(3,p 0x5ad6)] ?_
  decide +kernel

theorem step373468 : Forces 13 101 14 [1,3,6,0,7,12,8,0,11,5,13,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step296188 : Forces 13 101 13 [1,3,6,0,7,12,8,0,11,5,0,2] [] Required := by
  refine splitGap ?_ step373465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373466⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373467⟩, True.intro⟩, True.intro⟩, step373468⟩, True.intro⟩
  decide +kernel

theorem step296189 : Forces 13 101 13 [1,3,6,0,7,0,8,12,11,5,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d244731468a41852082902),(3,p 0xb5ac318c)] ?_
  decide +kernel

theorem step296190 : Forces 13 101 13 [1,3,6,0,7,0,8,0,11,5,12,2] [] Required := by
  refine priced 10002 [(1429,p 0x2a4a0e3c731458a41842082102),(1428,p 0x22420e3c63142108)] ?_
  decide +kernel

theorem step205054 : Forces 13 101 12 [1,3,6,0,7,0,8,0,11,5,0,2] [] Required := by
  refine splitGap ?_ step296186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step296187⟩, True.intro⟩, step296188⟩, True.intro⟩, step296189⟩, True.intro⟩, True.intro⟩, step296190⟩, True.intro⟩
  decide +kernel

theorem step205055 : Forces 13 101 12 [1,3,6,0,7,0,8,0,0,5,11,2] [] Required := by
  refine priced 10003 [(556,p 0xcaa4a0e44731458a41852082902),(1111,p 0xaa6420e3c731458841842082102),(2777,p 0x4c8420318c)] ?_
  decide +kernel

theorem step129953 : Forces 13 101 11 [1,3,6,0,7,0,8,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step205050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step205051⟩, True.intro⟩, step205052⟩, True.intro⟩, step205053⟩, step205054⟩, True.intro⟩, step205055⟩, True.intro⟩
  decide +kernel

theorem step71643 : Forces 13 101 10 [1,3,6,0,7,0,8,0,0,5,0,2] [] Required := by
  refine advance 0 3 ?_ step129953
  decide +kernel

theorem step33343 : Forces 13 101 9 [1,3,6,0,7,0,8,0,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step71643
  decide +kernel

theorem step205056 : Forces 13 101 12 [1,3,6,0,7,0,0,8,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step205057 : Forces 13 101 12 [1,3,6,11,7,0,0,8,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step296191 : Forces 13 101 13 [1,3,6,0,7,11,0,8,0,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step296192 : Forces 13 101 13 [1,3,6,12,7,11,0,8,0,5,0,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step373469 : Forces 13 101 14 [1,3,6,0,7,11,12,8,0,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step373470 : Forces 13 101 14 [1,3,6,13,7,11,12,8,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step373471 : Forces 13 101 14 [1,3,6,0,7,11,12,8,13,5,0,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step373472 : Forces 13 101 14 [1,3,6,0,7,11,12,8,0,5,13,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step296193 : Forces 13 101 13 [1,3,6,0,7,11,12,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step373469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373470⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373471⟩, True.intro⟩, step373472⟩, True.intro⟩
  decide +kernel

theorem step373473 : Forces 13 101 14 [1,3,6,0,7,11,0,8,12,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0992730839478a41852082902),(1,p 0xc98b50c5a4990730739468841842082102),(1,p 0x3262d44473982908)] ?_
  decide +kernel

theorem step373474 : Forces 13 101 14 [1,3,6,13,7,11,0,8,12,5,0,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step416318 : Forces 13 101 15 [1,3,6,0,7,11,13,8,12,5,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step416319 : Forces 13 101 15 [1,3,6,14,7,11,13,8,12,5,0,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step416320 : Forces 13 101 15 [1,3,6,0,7,11,13,8,12,5,14,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step373475 : Forces 13 101 14 [1,3,6,0,7,11,13,8,12,5,0,2] [] Required := by
  refine splitGap ?_ step416318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416319⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416320⟩, True.intro⟩
  decide +kernel

theorem step373476 : Forces 13 101 14 [1,3,6,0,7,11,0,8,12,5,13,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step296194 : Forces 13 101 13 [1,3,6,0,7,11,0,8,12,5,0,2] [] Required := by
  refine splitGap ?_ step373473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373474⟩, True.intro⟩, True.intro⟩, step373475⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373476⟩, True.intro⟩
  decide +kernel

theorem step373477 : Forces 13 101 14 [1,3,6,0,7,11,0,8,0,5,12,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step373478 : Forces 13 101 14 [1,3,6,13,7,11,0,8,0,5,12,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step437270 : Forces 13 101 16 [1,3,6,0,7,11,13,8,0,5,12,2] [15] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step437271 : Forces 13 101 16 [1,3,6,15,7,11,13,8,0,5,12,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step437272 : Forces 13 101 16 [1,3,6,0,7,11,13,8,15,5,12,2] [] Required := by
  refine collision 5 8 8 11 32 ?_
  decide +kernel

theorem step416321 : Forces 13 101 15 [1,3,6,0,7,11,13,8,0,5,12,2] [] Required := by
  refine splitGap ?_ step437270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437271⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437272⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373479 : Forces 13 101 14 [1,3,6,0,7,11,13,8,0,5,12,2] [] Required := by
  refine advance 10 12 ?_ step416321
  decide +kernel

theorem step373480 : Forces 13 101 14 [1,3,6,0,7,11,0,8,13,5,12,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step296195 : Forces 13 101 13 [1,3,6,0,7,11,0,8,0,5,12,2] [] Required := by
  refine splitGap ?_ step373477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373478⟩, True.intro⟩, True.intro⟩, step373479⟩, True.intro⟩, step373480⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205058 : Forces 13 101 12 [1,3,6,0,7,11,0,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step296191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step296192⟩, True.intro⟩, True.intro⟩, step296193⟩, True.intro⟩, step296194⟩, True.intro⟩, step296195⟩, True.intro⟩
  decide +kernel

theorem step296196 : Forces 13 101 13 [1,3,6,0,7,0,11,8,0,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step296197 : Forces 13 101 13 [1,3,6,12,7,0,11,8,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step296198 : Forces 13 101 13 [1,3,6,0,7,12,11,8,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step296199 : Forces 13 101 13 [1,3,6,0,7,0,11,8,12,5,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d244731468a41852082902),(3,p 0xb5ac318c)] ?_
  decide +kernel

theorem step296200 : Forces 13 101 13 [1,3,6,0,7,0,11,8,0,5,12,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step205059 : Forces 13 101 12 [1,3,6,0,7,0,11,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step296196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step296197⟩, True.intro⟩, step296198⟩, True.intro⟩, True.intro⟩, step296199⟩, True.intro⟩, step296200⟩, True.intro⟩
  decide +kernel

theorem step205060 : Forces 13 101 12 [1,3,6,0,7,0,0,8,11,5,0,2] [] Required := by
  refine priced 10000 [(1071,p 0x3262d4316918b41544831468a41852082902),(358,p 0xc98b5113463142108),(714,p 0x1e318c)] ?_
  decide +kernel

theorem step205061 : Forces 13 101 12 [1,3,6,0,7,0,0,8,0,5,11,2] [] Required := by
  refine priced 5 [(1,p 0xa9494113c631458841842082102),(1,p 0x25291e318c),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step129954 : Forces 13 101 11 [1,3,6,0,7,0,0,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step205056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step205057⟩, True.intro⟩, step205058⟩, step205059⟩, True.intro⟩, step205060⟩, True.intro⟩, step205061⟩, True.intro⟩
  decide +kernel

theorem step71644 : Forces 13 101 10 [1,3,6,0,7,0,0,8,0,5,0,2] [] Required := by
  refine advance 0 3 ?_ step129954
  decide +kernel

theorem step33344 : Forces 13 101 9 [1,3,6,0,7,0,0,8,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step71644
  decide +kernel

theorem step33345 : Forces 13 101 9 [1,3,6,0,7,0,0,0,8,5,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d255544731468a41852082902),(1,p 0x316b2279a318a),(1,p 0xb5ac89e318c)] ?_
  decide +kernel

theorem step33346 : Forces 13 101 9 [1,3,6,0,7,0,0,0,0,5,8,2] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

theorem step14701 : Forces 13 101 8 [1,3,6,0,7,0,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step33340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step33341⟩, True.intro⟩, step33342⟩, step33343⟩, step33344⟩, step33345⟩, True.intro⟩, step33346⟩, True.intro⟩
  decide +kernel

theorem step33347 : Forces 13 101 9 [1,3,6,0,0,7,0,0,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62278a41852082902),(1,p 0xc98b5194d320e61e68841842082102),(1,p 0xc98b5134d11ce61a2908)] ?_
  decide +kernel

theorem step33348 : Forces 13 101 9 [1,3,6,8,0,7,0,0,0,5,0,2] [] Required := by
  refine priced 16 [(3,p 0xc98b51555120e61a3148),(1,p 0xc98b51544f1ce61a3148)] ?_
  decide +kernel

theorem step205062 : Forces 13 101 12 [1,3,6,0,8,7,0,0,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839478a41852082902),(1,p 0x64c5a8ca6990730739468841842082102),(1,p 0x3262d44d34473982908)] ?_
  decide +kernel

theorem step205063 : Forces 13 101 12 [1,3,6,11,8,7,0,0,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c8),(1,p 0x3262d46534c839839ca),(1,p 0x19316a269a239cc)] ?_
  decide +kernel

theorem step296201 : Forces 13 101 13 [1,3,6,0,8,7,11,0,0,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d4659250712830841478a41852082902),(1,p 0x19316a32992838841868841842082102),(1,p 0xc98b5134c841c2908)] ?_
  decide +kernel

theorem step296202 : Forces 13 101 13 [1,3,6,12,8,7,11,0,0,5,0,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step373481 : Forces 13 101 14 [1,3,6,0,8,7,11,12,0,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step373482 : Forces 13 101 14 [1,3,6,13,8,7,11,12,0,5,0,2] [] Required := by
  refine collision 0 4 6 8 23 ?_
  decide +kernel

theorem step373483 : Forces 13 101 14 [1,3,6,0,8,7,11,12,13,5,0,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step373484 : Forces 13 101 14 [1,3,6,0,8,7,11,12,0,5,13,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step296203 : Forces 13 101 13 [1,3,6,0,8,7,11,12,0,5,0,2] [] Required := by
  refine splitGap ?_ step373481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373482⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373483⟩, True.intro⟩, step373484⟩, True.intro⟩
  decide +kernel

theorem step373485 : Forces 13 101 14 [1,3,6,0,8,7,11,0,12,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step373486 : Forces 13 101 14 [1,3,6,13,8,7,11,0,12,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a),(1,p 0x64c5a862d24c941c420c),(1,p 0x19316a26420e)] ?_
  decide +kernel

theorem step416322 : Forces 13 101 15 [1,3,6,0,8,7,11,13,12,5,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step416323 : Forces 13 101 15 [1,3,6,14,8,7,11,13,12,5,0,2] [] Required := by
  refine collision 0 4 6 8 24 ?_
  decide +kernel

theorem step416324 : Forces 13 101 15 [1,3,6,0,8,7,11,13,12,5,14,2] [] Required := by
  refine collision 5 8 8 11 31 ?_
  decide +kernel

theorem step373487 : Forces 13 101 14 [1,3,6,0,8,7,11,13,12,5,0,2] [] Required := by
  refine splitGap ?_ step416322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416323⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416324⟩, True.intro⟩
  decide +kernel

theorem step373488 : Forces 13 101 14 [1,3,6,0,8,7,11,0,12,5,13,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step296204 : Forces 13 101 13 [1,3,6,0,8,7,11,0,12,5,0,2] [] Required := by
  refine splitGap ?_ step373485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373486⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373487⟩, True.intro⟩, True.intro⟩, step373488⟩, True.intro⟩
  decide +kernel

theorem step296205 : Forces 13 101 13 [1,3,6,0,8,7,11,0,0,5,12,2] [] Required := by
  refine priced 10000 [(3333,p 0x5512107162106),(3334,p 0x264210)] ?_
  decide +kernel

theorem step205064 : Forces 13 101 12 [1,3,6,0,8,7,11,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step296201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step296202⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296203⟩, step296204⟩, True.intro⟩, step296205⟩, True.intro⟩
  decide +kernel

theorem step296206 : Forces 13 101 13 [1,3,6,0,8,7,0,11,0,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step296207 : Forces 13 101 13 [1,3,6,12,8,7,0,11,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step373489 : Forces 13 101 14 [1,3,6,0,8,7,12,11,0,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step373490 : Forces 13 101 14 [1,3,6,13,8,7,12,11,0,5,0,2] [] Required := by
  refine collision 0 4 6 8 23 ?_
  decide +kernel

theorem step416325 : Forces 13 101 15 [1,3,6,0,8,7,12,11,13,5,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step416326 : Forces 13 101 15 [1,3,6,14,8,7,12,11,13,5,0,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step416327 : Forces 13 101 15 [1,3,6,0,8,7,12,11,13,5,14,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step373491 : Forces 13 101 14 [1,3,6,0,8,7,12,11,13,5,0,2] [] Required := by
  refine splitGap ?_ step416325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416327⟩, True.intro⟩
  decide +kernel

theorem step373492 : Forces 13 101 14 [1,3,6,0,8,7,12,11,0,5,13,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step296208 : Forces 13 101 13 [1,3,6,0,8,7,12,11,0,5,0,2] [] Required := by
  refine splitGap ?_ step373489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373490⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373491⟩, True.intro⟩, step373492⟩, True.intro⟩
  decide +kernel

theorem step373493 : Forces 13 101 14 [1,3,6,0,8,7,0,11,12,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0992730839478a41852082902),(1,p 0xc98b50c5a4990730739468841842082102),(1,p 0x3262d44473982908)] ?_
  decide +kernel

theorem step373494 : Forces 13 101 14 [1,3,6,13,8,7,0,11,12,5,0,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step373495 : Forces 13 101 14 [1,3,6,0,8,7,13,11,12,5,0,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step373496 : Forces 13 101 14 [1,3,6,0,8,7,0,11,12,5,13,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step296209 : Forces 13 101 13 [1,3,6,0,8,7,0,11,12,5,0,2] [] Required := by
  refine splitGap ?_ step373493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373494⟩, True.intro⟩, True.intro⟩, step373495⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373496⟩, True.intro⟩
  decide +kernel

theorem step296210 : Forces 13 101 13 [1,3,6,0,8,7,0,11,0,5,12,2] [] Required := by
  refine priced 9998 [(833,p 0x64a4a0890730739468a41852082902),(2500,p 0x14948739c2108)] ?_
  decide +kernel

theorem step205065 : Forces 13 101 12 [1,3,6,0,8,7,0,11,0,5,0,2] [] Required := by
  refine splitGap ?_ step296206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step296207⟩, True.intro⟩, True.intro⟩, step296208⟩, True.intro⟩, step296209⟩, True.intro⟩, step296210⟩, True.intro⟩
  decide +kernel

theorem step205066 : Forces 13 101 12 [1,3,6,0,8,7,0,0,11,5,0,2] [] Required := by
  refine priced 9998 [(833,p 0x3262d431692a990730739468a41852082902),(2500,p 0x62d644739c2108),(2500,p 0x2239ce)] ?_
  decide +kernel

theorem step205067 : Forces 13 101 12 [1,3,6,0,8,7,0,0,0,5,11,2] [] Required := by
  refine priced 10 [(1,p 0xaa688e730739458841842082102),(1,p 0x5533c739858841842082102),(4,p 0x9a239ce)] ?_
  decide +kernel

theorem step129955 : Forces 13 101 11 [1,3,6,0,8,7,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step205062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step205063⟩, True.intro⟩, True.intro⟩, step205064⟩, step205065⟩, step205066⟩, True.intro⟩, step205067⟩, True.intro⟩
  decide +kernel

theorem step71645 : Forces 13 101 10 [1,3,6,0,8,7,0,0,0,5,0,2] [] Required := by
  refine advance 0 3 ?_ step129955
  decide +kernel

theorem step33349 : Forces 13 101 9 [1,3,6,0,8,7,0,0,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step71645
  decide +kernel

theorem step205068 : Forces 13 101 12 [1,3,6,0,0,7,8,0,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062278a41852082902),(1,p 0x64c5a8ca64a0e21061e68841842082102),(1,p 0x3262d44d321071a2908)] ?_
  decide +kernel

theorem step205069 : Forces 13 101 12 [1,3,6,11,0,7,8,0,0,5,0,2] [] Required := by
  refine priced 10006 [(455,p 0x3262d465529071483111ca40e51862883142),(1818,p 0xc98b5154c841c314a)] ?_
  decide +kernel

theorem step296211 : Forces 13 101 13 [1,3,6,0,11,7,8,0,0,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d4659250712830841478a41852082902),(1,p 0x19316a32992838841868841842082102),(1,p 0xc98b5134c841c2908)] ?_
  decide +kernel

theorem step296212 : Forces 13 101 13 [1,3,6,12,11,7,8,0,0,5,0,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step373497 : Forces 13 101 14 [1,3,6,0,11,7,8,12,0,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step373498 : Forces 13 101 14 [1,3,6,13,11,7,8,12,0,5,0,2] [] Required := by
  refine priced 10000 [(152,p 0xc98b519312816938a4984a4a),(48,p 0x64c5a8c98940b49c524c),(219,p 0x3262d464c4a05a4e),(200,p 0x3262d464c4a0524e),(19,p 0x3262d464b4a0524e),(76,p 0x19316a325a50),(38,p 0x19316a325250),(19,p 0x19316a2a5250),(915,p 0x64c5a85252)] ?_
  decide +kernel

theorem step373499 : Forces 13 101 14 [1,3,6,0,11,7,8,12,13,5,0,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step373500 : Forces 13 101 14 [1,3,6,0,11,7,8,12,0,5,13,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step296213 : Forces 13 101 13 [1,3,6,0,11,7,8,12,0,5,0,2] [] Required := by
  refine splitGap ?_ step373497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373498⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373499⟩, True.intro⟩, step373500⟩, True.intro⟩
  decide +kernel

theorem step373501 : Forces 13 101 14 [1,3,6,0,11,7,8,0,12,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step373502 : Forces 13 101 14 [1,3,6,13,11,7,8,0,12,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a),(1,p 0x64c5a862d24c941c420c),(1,p 0x19316a26420e)] ?_
  decide +kernel

theorem step416328 : Forces 13 101 15 [1,3,6,0,11,7,8,13,12,5,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step416329 : Forces 13 101 15 [1,3,6,14,11,7,8,13,12,5,0,2] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step416330 : Forces 13 101 15 [1,3,6,0,11,7,8,13,12,5,14,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step373503 : Forces 13 101 14 [1,3,6,0,11,7,8,13,12,5,0,2] [] Required := by
  refine splitGap ?_ step416328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416329⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416330⟩, True.intro⟩
  decide +kernel

theorem step373504 : Forces 13 101 14 [1,3,6,0,11,7,8,0,12,5,13,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step296214 : Forces 13 101 13 [1,3,6,0,11,7,8,0,12,5,0,2] [] Required := by
  refine splitGap ?_ step373501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373502⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373503⟩, True.intro⟩, True.intro⟩, step373504⟩, True.intro⟩
  decide +kernel

theorem step296215 : Forces 13 101 13 [1,3,6,0,11,7,8,0,0,5,12,2] [] Required := by
  refine priced 10000 [(3333,p 0x5512107162106),(3334,p 0x264210)] ?_
  decide +kernel

theorem step205070 : Forces 13 101 12 [1,3,6,0,11,7,8,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step296211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step296212⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296213⟩, step296214⟩, True.intro⟩, step296215⟩, True.intro⟩
  decide +kernel

theorem step205071 : Forces 13 101 12 [1,3,6,0,0,7,8,11,0,5,0,2] [] Required := by
  refine priced 10001 [(1667,p 0xc98b51529281e58841842082102),(833,p 0x3262d45494a06922106),(833,p 0x94a4294a)] ?_
  decide +kernel

theorem step296216 : Forces 13 101 13 [1,3,6,0,0,7,8,0,11,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e25062278a41852082902),(1,p 0x3262d43169264a0e21061e68841842082102),(1,p 0xc98b51321071a2908)] ?_
  decide +kernel

theorem step296217 : Forces 13 101 13 [1,3,6,12,0,7,8,0,11,5,0,2] [] Required := by
  refine priced 10002 [(286,p 0x19316a18b49729071483111ca40c51862883142),(571,p 0x3262d431692a4a0e21061e3148),(1143,p 0xc98b51321071a2948)] ?_
  decide +kernel

theorem step373505 : Forces 13 101 14 [1,3,6,0,12,7,8,0,11,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step373506 : Forces 13 101 14 [1,3,6,13,12,7,8,0,11,5,0,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step416331 : Forces 13 101 15 [1,3,6,0,12,7,8,13,11,5,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step416332 : Forces 13 101 15 [1,3,6,14,12,7,8,13,11,5,0,2] [] Required := by
  refine collision 0 4 7 9 24 ?_
  decide +kernel

theorem step416333 : Forces 13 101 15 [1,3,6,0,12,7,8,13,11,5,14,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step373507 : Forces 13 101 14 [1,3,6,0,12,7,8,13,11,5,0,2] [] Required := by
  refine splitGap ?_ step416331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416332⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416333⟩, True.intro⟩
  decide +kernel

theorem step373508 : Forces 13 101 14 [1,3,6,0,12,7,8,0,11,5,13,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step296218 : Forces 13 101 13 [1,3,6,0,12,7,8,0,11,5,0,2] [] Required := by
  refine splitGap ?_ step373505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373506⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373507⟩, True.intro⟩, True.intro⟩, step373508⟩, True.intro⟩
  decide +kernel

theorem step296219 : Forces 13 101 13 [1,3,6,0,0,7,8,12,11,5,0,2] [] Required := by
  refine priced 10 [(1,p 0x3262d431691e58841842082102),(1,p 0x19316a1e58841842082102)] ?_
  decide +kernel

theorem step296220 : Forces 13 101 13 [1,3,6,0,0,7,8,0,11,5,12,2] [] Required := by
  refine priced 10001 [(1667,p 0x264a0e21061e58841842082102),(1666,p 0x21081a2108)] ?_
  decide +kernel

theorem step205072 : Forces 13 101 12 [1,3,6,0,0,7,8,0,11,5,0,2] [] Required := by
  refine splitGap ?_ step296216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step296217⟩, step296218⟩, True.intro⟩, True.intro⟩, step296219⟩, True.intro⟩, True.intro⟩, step296220⟩, True.intro⟩
  decide +kernel

theorem step205073 : Forces 13 101 12 [1,3,6,0,0,7,8,0,0,5,11,2] [] Required := by
  refine priced 2 [(1,p 0x55121071a2108)] ?_
  decide +kernel

theorem step129956 : Forces 13 101 11 [1,3,6,0,0,7,8,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step205068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step205069⟩, step205070⟩, True.intro⟩, True.intro⟩, step205071⟩, step205072⟩, True.intro⟩, step205073⟩, True.intro⟩
  decide +kernel

theorem step71646 : Forces 13 101 10 [1,3,6,0,0,7,8,0,0,5,0,2] [] Required := by
  refine advance 0 3 ?_ step129956
  decide +kernel

theorem step33350 : Forces 13 101 9 [1,3,6,0,0,7,8,0,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step71646
  decide +kernel

theorem step205074 : Forces 13 101 12 [1,3,6,0,0,7,0,8,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step205075 : Forces 13 101 12 [1,3,6,11,0,7,0,8,0,5,0,2] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step296221 : Forces 13 101 13 [1,3,6,0,11,7,0,8,0,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step296222 : Forces 13 101 13 [1,3,6,12,11,7,0,8,0,5,0,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step373509 : Forces 13 101 14 [1,3,6,0,11,7,12,8,0,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step373510 : Forces 13 101 14 [1,3,6,13,11,7,12,8,0,5,0,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step373511 : Forces 13 101 14 [1,3,6,0,11,7,12,8,13,5,0,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step373512 : Forces 13 101 14 [1,3,6,0,11,7,12,8,0,5,13,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step296223 : Forces 13 101 13 [1,3,6,0,11,7,12,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step373509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373510⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373511⟩, True.intro⟩, step373512⟩, True.intro⟩
  decide +kernel

theorem step373513 : Forces 13 101 14 [1,3,6,0,11,7,0,8,12,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0992730839478a41852082902),(1,p 0xc98b50c5a4990730739468841842082102),(1,p 0x3262d44473982908)] ?_
  decide +kernel

theorem step373514 : Forces 13 101 14 [1,3,6,13,11,7,0,8,12,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0992730839439c8),(1,p 0x64c5a862d24c839839ca),(1,p 0x19316a2239cc)] ?_
  decide +kernel

theorem step373515 : Forces 13 101 14 [1,3,6,0,11,7,13,8,12,5,0,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step373516 : Forces 13 101 14 [1,3,6,0,11,7,0,8,12,5,13,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step296224 : Forces 13 101 13 [1,3,6,0,11,7,0,8,12,5,0,2] [] Required := by
  refine splitGap ?_ step373513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373514⟩, True.intro⟩, True.intro⟩, step373515⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373516⟩, True.intro⟩
  decide +kernel

theorem step296225 : Forces 13 101 13 [1,3,6,0,11,7,0,8,0,5,12,2] [] Required := by
  refine priced 10001 [(1429,p 0x2a525044839858841842082102),(1428,p 0xa9294111ce6122106)] ?_
  decide +kernel

theorem step205076 : Forces 13 101 12 [1,3,6,0,11,7,0,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step296221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step296222⟩, True.intro⟩, True.intro⟩, step296223⟩, True.intro⟩, step296224⟩, True.intro⟩, step296225⟩, True.intro⟩
  decide +kernel

theorem step205077 : Forces 13 101 12 [1,3,6,0,0,7,11,8,0,5,0,2] [] Required := by
  refine priced 10001 [(1667,p 0xc98b51529281e58841842082102),(833,p 0x3262d45494a06922106),(833,p 0x94a4294a)] ?_
  decide +kernel

theorem step205078 : Forces 13 101 12 [1,3,6,0,0,7,0,8,11,5,0,2] [] Required := by
  refine priced 10001 [(1667,p 0xc98b51120e61a58841842082102),(833,p 0x3262d44483986922106)] ?_
  decide +kernel

theorem step205079 : Forces 13 101 12 [1,3,6,0,0,7,0,8,0,5,11,2] [] Required := by
  refine priced 10001 [(1429,p 0xa94941120e61a58841842082102),(1428,p 0x2a4a504473986922106)] ?_
  decide +kernel

theorem step129957 : Forces 13 101 11 [1,3,6,0,0,7,0,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step205074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step205075⟩, step205076⟩, True.intro⟩, step205077⟩, True.intro⟩, step205078⟩, True.intro⟩, step205079⟩, True.intro⟩
  decide +kernel

theorem step71647 : Forces 13 101 10 [1,3,6,0,0,7,0,8,0,5,0,2] [] Required := by
  refine advance 0 3 ?_ step129957
  decide +kernel

theorem step33351 : Forces 13 101 9 [1,3,6,0,0,7,0,8,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step71647
  decide +kernel

theorem step33352 : Forces 13 101 9 [1,3,6,0,0,7,0,0,8,5,0,2] [] Required := by
  refine priced 10003 [(1429,p 0x64c5a862d255320e61e68a41842082102),(1428,p 0x5ad644739c294a)] ?_
  decide +kernel

theorem step33353 : Forces 13 101 9 [1,3,6,0,0,7,0,0,0,5,8,2] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

theorem step14702 : Forces 13 101 8 [1,3,6,0,0,7,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step33347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step33348⟩, step33349⟩, True.intro⟩, step33350⟩, step33351⟩, step33352⟩, True.intro⟩, step33353⟩, True.intro⟩
  decide +kernel

end Pure13L101
