import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33620 : Forces 13 101 9 [1,3,0,0,0,0,7,0,6,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c92839344f2c518828c2),(1,p 0xc98b50c5a499283913cd24418820c2),(1,p 0x64c5a8990838f34b1c318818c2)] ?_
  decide +kernel

theorem step33621 : Forces 13 101 9 [1,3,8,0,0,0,7,0,6,5,0,2] [] Required := by
  refine collision 1 3 8 10 11 ?_
  decide +kernel

theorem step72407 : Forces 13 101 10 [1,3,0,8,0,0,7,0,6,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c9a239482c518828c2),(1,p 0x64c5a862d24c941c89e314824418820c2),(1,p 0x3262d44c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step72408 : Forces 13 101 10 [1,3,9,8,0,0,7,0,6,5,0,2] [] Required := by
  refine priced 5001 [(278,p 0x3262d431692a520e54f1ca40a51852882942),(833,p 0x3262d44c841c79a2948)] ?_
  decide +kernel

theorem step131230 : Forces 13 101 11 [1,3,0,8,9,0,7,0,6,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step131231 : Forces 13 101 11 [1,3,10,8,9,0,7,0,6,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step131232 : Forces 13 101 11 [1,3,0,8,9,10,7,0,6,5,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step131233 : Forces 13 101 11 [1,3,0,8,9,0,7,10,6,5,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step131234 : Forces 13 101 11 [1,3,0,8,9,0,7,0,6,5,10,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step72409 : Forces 13 101 10 [1,3,0,8,9,0,7,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step131230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131231⟩, True.intro⟩, True.intro⟩, step131232⟩, True.intro⟩, step131233⟩, True.intro⟩, True.intro⟩, step131234⟩, True.intro⟩
  decide +kernel

theorem step72410 : Forces 13 101 10 [1,3,0,8,0,9,7,0,6,5,0,2] [] Required := by
  refine priced 10002 [(833,p 0x3262d431692a520e21061e394824418820c2),(834,p 0x19316a18b49525071e314824418820c2)] ?_
  decide +kernel

theorem step72411 : Forces 13 101 10 [1,3,0,8,0,0,7,9,6,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step72412 : Forces 13 101 10 [1,3,0,8,0,0,7,0,6,5,9,2] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step33622 : Forces 13 101 9 [1,3,0,8,0,0,7,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step72407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72408⟩, True.intro⟩, step72409⟩, step72410⟩, True.intro⟩, step72411⟩, True.intro⟩, True.intro⟩, step72412⟩, True.intro⟩
  decide +kernel

theorem step72413 : Forces 13 101 10 [1,3,0,0,8,0,7,0,6,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step131235 : Forces 13 101 11 [1,3,9,0,8,0,7,0,6,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step131236 : Forces 13 101 11 [1,3,9,10,8,0,7,0,6,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step416550 : Forces 13 101 15 [1,3,9,0,8,10,7,0,6,5,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step416551 : Forces 13 101 15 [1,3,9,14,8,10,7,0,6,5,0,2] [] Required := by
  refine priced 8 [(1,p 0x64c5a862d254a41c4a0c)] ?_
  decide +kernel

theorem step416552 : Forces 13 101 15 [1,3,9,0,8,10,7,14,6,5,0,2] [] Required := by
  refine collision 4 7 7 10 25 ?_
  decide +kernel

theorem step416553 : Forces 13 101 15 [1,3,9,0,8,10,7,0,6,5,14,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step374101 : Forces 13 101 14 [1,3,9,0,8,10,7,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step416550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416551⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416552⟩, True.intro⟩, True.intro⟩, step416553⟩, True.intro⟩
  decide +kernel

theorem step296878 : Forces 13 101 13 [1,3,9,0,8,10,7,0,6,5,0,2] [] Required := by
  refine advance 0 3 ?_ step374101
  decide +kernel

theorem step205991 : Forces 13 101 12 [1,3,9,0,8,10,7,0,6,5,0,2] [] Required := by
  refine advance 1 3 ?_ step296878
  decide +kernel

theorem step131237 : Forces 13 101 11 [1,3,9,0,8,10,7,0,6,5,0,2] [] Required := by
  refine advance 8 10 ?_ step205991
  decide +kernel

theorem step131238 : Forces 13 101 11 [1,3,9,0,8,0,7,10,6,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step131239 : Forces 13 101 11 [1,3,9,0,8,0,7,0,6,5,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step72414 : Forces 13 101 10 [1,3,9,0,8,0,7,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step131235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131236⟩, True.intro⟩, step131237⟩, True.intro⟩, step131238⟩, True.intro⟩, True.intro⟩, step131239⟩, True.intro⟩
  decide +kernel

theorem step131240 : Forces 13 101 11 [1,3,0,9,8,0,7,0,6,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step131241 : Forces 13 101 11 [1,3,10,9,8,0,7,0,6,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step131242 : Forces 13 101 11 [1,3,0,9,8,10,7,0,6,5,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step131243 : Forces 13 101 11 [1,3,0,9,8,0,7,10,6,5,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step131244 : Forces 13 101 11 [1,3,0,9,8,0,7,0,6,5,10,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step72415 : Forces 13 101 10 [1,3,0,9,8,0,7,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step131240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131241⟩, True.intro⟩, True.intro⟩, step131242⟩, True.intro⟩, step131243⟩, True.intro⟩, True.intro⟩, step131244⟩, True.intro⟩
  decide +kernel

theorem step131245 : Forces 13 101 11 [1,3,0,0,8,9,7,0,6,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step296879 : Forces 13 101 13 [1,3,10,0,8,9,7,0,6,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step296880 : Forces 13 101 13 [1,3,10,12,8,9,7,0,6,5,0,2] [] Required := by
  refine priced 10001 [(286,p 0xc98b50c5a4b94838a418420a),(571,p 0x64c5a862d254941c420c),(1143,p 0x19316a26420e)] ?_
  decide +kernel

theorem step296881 : Forces 13 101 13 [1,3,10,0,8,9,7,12,6,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step296882 : Forces 13 101 13 [1,3,10,0,8,9,7,0,6,5,12,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step205992 : Forces 13 101 12 [1,3,10,0,8,9,7,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step296879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step296880⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296881⟩, True.intro⟩, True.intro⟩, step296882⟩, True.intro⟩
  decide +kernel

theorem step131246 : Forces 13 101 11 [1,3,10,0,8,9,7,0,6,5,0,2] [] Required := by
  refine advance 8 10 ?_ step205992
  decide +kernel

theorem step296883 : Forces 13 101 13 [1,3,0,10,8,9,7,0,6,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step296884 : Forces 13 101 13 [1,3,12,10,8,9,7,0,6,5,0,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step296885 : Forces 13 101 13 [1,3,0,10,8,9,7,12,6,5,0,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step296886 : Forces 13 101 13 [1,3,0,10,8,9,7,0,6,5,12,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step205993 : Forces 13 101 12 [1,3,0,10,8,9,7,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step296883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296885⟩, True.intro⟩, True.intro⟩, step296886⟩, True.intro⟩
  decide +kernel

theorem step131247 : Forces 13 101 11 [1,3,0,10,8,9,7,0,6,5,0,2] [] Required := by
  refine advance 8 10 ?_ step205993
  decide +kernel

theorem step131248 : Forces 13 101 11 [1,3,0,0,8,9,7,10,6,5,0,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step131249 : Forces 13 101 11 [1,3,0,0,8,9,7,0,6,5,10,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step72416 : Forces 13 101 10 [1,3,0,0,8,9,7,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step131245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131246⟩, step131247⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131248⟩, True.intro⟩, True.intro⟩, step131249⟩, True.intro⟩
  decide +kernel

theorem step72417 : Forces 13 101 10 [1,3,0,0,8,0,7,9,6,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step72418 : Forces 13 101 10 [1,3,0,0,8,0,7,0,6,5,9,2] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step33623 : Forces 13 101 9 [1,3,0,0,8,0,7,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step72413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72414⟩, step72415⟩, True.intro⟩, step72416⟩, True.intro⟩, step72417⟩, True.intro⟩, True.intro⟩, step72418⟩, True.intro⟩
  decide +kernel

theorem step72419 : Forces 13 101 10 [1,3,0,0,0,8,7,0,6,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step131250 : Forces 13 101 11 [1,3,9,0,0,8,7,0,6,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e25062278a41852082902),(1,p 0x3262d43169264a0e21061e68841842082102),(1,p 0xc98b51321071a2908)] ?_
  decide +kernel

theorem step131251 : Forces 13 101 11 [1,3,9,10,0,8,7,0,6,5,0,2] [] Required := by
  refine priced 6 [(1,p 0x64c5a862d254941c420c3c62902946)] ?_
  decide +kernel

theorem step416554 : Forces 13 101 15 [1,3,9,0,10,8,7,0,6,5,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step416555 : Forces 13 101 15 [1,3,9,14,10,8,7,0,6,5,0,2] [] Required := by
  refine priced 8 [(1,p 0x64c5a862d254a41c4a0c)] ?_
  decide +kernel

theorem step416556 : Forces 13 101 15 [1,3,9,0,10,8,7,14,6,5,0,2] [] Required := by
  refine collision 4 7 7 10 25 ?_
  decide +kernel

theorem step416557 : Forces 13 101 15 [1,3,9,0,10,8,7,0,6,5,14,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step374102 : Forces 13 101 14 [1,3,9,0,10,8,7,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step416554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416555⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416556⟩, True.intro⟩, True.intro⟩, step416557⟩, True.intro⟩
  decide +kernel

theorem step296887 : Forces 13 101 13 [1,3,9,0,10,8,7,0,6,5,0,2] [] Required := by
  refine advance 0 3 ?_ step374102
  decide +kernel

theorem step205994 : Forces 13 101 12 [1,3,9,0,10,8,7,0,6,5,0,2] [] Required := by
  refine advance 1 3 ?_ step296887
  decide +kernel

theorem step131252 : Forces 13 101 11 [1,3,9,0,10,8,7,0,6,5,0,2] [] Required := by
  refine advance 8 10 ?_ step205994
  decide +kernel

theorem step131253 : Forces 13 101 11 [1,3,9,0,0,8,7,10,6,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682278a41852082902),(1,p 0x3262d431691e68841842082102),(1,p 0x19316a1a2908)] ?_
  decide +kernel

theorem step131254 : Forces 13 101 11 [1,3,9,0,0,8,7,0,6,5,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step72420 : Forces 13 101 10 [1,3,9,0,0,8,7,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step131250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131251⟩, step131252⟩, True.intro⟩, True.intro⟩, step131253⟩, True.intro⟩, True.intro⟩, step131254⟩, True.intro⟩
  decide +kernel

theorem step72421 : Forces 13 101 10 [1,3,0,9,0,8,7,0,6,5,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step131255 : Forces 13 101 11 [1,3,0,0,9,8,7,0,6,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step296888 : Forces 13 101 13 [1,3,10,0,9,8,7,0,6,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step296889 : Forces 13 101 13 [1,3,10,12,9,8,7,0,6,5,0,2] [] Required := by
  refine priced 10001 [(286,p 0xc98b50c5a4b94838a418420a),(571,p 0x64c5a862d254941c420c),(1143,p 0x19316a26420e)] ?_
  decide +kernel

theorem step296890 : Forces 13 101 13 [1,3,10,0,9,8,7,12,6,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step296891 : Forces 13 101 13 [1,3,10,0,9,8,7,0,6,5,12,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step205995 : Forces 13 101 12 [1,3,10,0,9,8,7,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step296888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step296889⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296890⟩, True.intro⟩, True.intro⟩, step296891⟩, True.intro⟩
  decide +kernel

theorem step131256 : Forces 13 101 11 [1,3,10,0,9,8,7,0,6,5,0,2] [] Required := by
  refine advance 8 10 ?_ step205995
  decide +kernel

theorem step296892 : Forces 13 101 13 [1,3,0,10,9,8,7,0,6,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step296893 : Forces 13 101 13 [1,3,12,10,9,8,7,0,6,5,0,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step296894 : Forces 13 101 13 [1,3,0,10,9,8,7,12,6,5,0,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step296895 : Forces 13 101 13 [1,3,0,10,9,8,7,0,6,5,12,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step205996 : Forces 13 101 12 [1,3,0,10,9,8,7,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step296892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296893⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296894⟩, True.intro⟩, True.intro⟩, step296895⟩, True.intro⟩
  decide +kernel

theorem step131257 : Forces 13 101 11 [1,3,0,10,9,8,7,0,6,5,0,2] [] Required := by
  refine advance 8 10 ?_ step205996
  decide +kernel

theorem step131258 : Forces 13 101 11 [1,3,0,0,9,8,7,10,6,5,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step131259 : Forces 13 101 11 [1,3,0,0,9,8,7,0,6,5,10,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step72422 : Forces 13 101 10 [1,3,0,0,9,8,7,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step131255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131256⟩, step131257⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131258⟩, True.intro⟩, True.intro⟩, step131259⟩, True.intro⟩
  decide +kernel

theorem step72423 : Forces 13 101 10 [1,3,0,0,0,8,7,9,6,5,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step72424 : Forces 13 101 10 [1,3,0,0,0,8,7,0,6,5,9,2] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step33624 : Forces 13 101 9 [1,3,0,0,0,8,7,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step72419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72420⟩, step72421⟩, step72422⟩, True.intro⟩, True.intro⟩, step72423⟩, True.intro⟩, True.intro⟩, step72424⟩, True.intro⟩
  decide +kernel

theorem step33625 : Forces 13 101 9 [1,3,0,0,0,0,7,8,6,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step33626 : Forces 13 101 9 [1,3,0,0,0,0,7,0,6,5,8,2] [] Required := by
  refine priced 5 [(1,p 0xa92838f3cb24418818c2),(1,p 0x6962108)] ?_
  decide +kernel

theorem step14752 : Forces 13 101 8 [1,3,0,0,0,0,7,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step33620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33621⟩, step33622⟩, step33623⟩, step33624⟩, True.intro⟩, step33625⟩, True.intro⟩, True.intro⟩, step33626⟩, True.intro⟩
  decide +kernel

theorem step14753 : Forces 13 101 8 [1,3,0,0,0,0,0,7,6,5,0,2] [] Required := by
  refine priced 40 [(3,p 0xc98b50c5a462d055344d34518828c2),(1,p 0xc98b50c5a462d05533cd24418820c2),(1,p 0xc98b50c5a462d04d134d24318818c2)] ?_
  decide +kernel

theorem step14754 : Forces 13 101 8 [1,3,0,0,0,0,0,0,6,5,7,2] [] Required := by
  refine priced 3 [(1,p 0x1344f34b1c318818c2)] ?_
  decide +kernel

theorem step14755 : Forces 13 101 8 [1,3,0,0,0,0,0,0,0,5,6,2] [7] Required := by
  refine priced 18 [(1,p 0x6594d344f2c518828c2),(1,p 0x6534d13cd24418820c2),(1,p 0x4d344f34b1c318818c2)] ?_
  decide +kernel

theorem step14756 : Forces 13 101 8 [1,3,7,0,0,0,0,0,0,5,6,2] [] Required := by
  refine collision 0 3 9 11 11 ?_
  decide +kernel

theorem step72425 : Forces 13 101 10 [1,3,0,7,0,0,0,0,0,5,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32ca69a239482c518828c2),(1,p 0x329a689e314824418820c2),(1,p 0x269a279a29481c318818c2)] ?_
  decide +kernel

theorem step72426 : Forces 13 101 10 [1,3,9,7,0,0,0,0,0,5,6,2] [] Required := by
  refine collision 0 3 9 12 13 ?_
  decide +kernel

theorem step72427 : Forces 13 101 10 [1,3,0,7,9,0,0,0,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x4d13c631818c6)] ?_
  decide +kernel

theorem step131260 : Forces 13 101 11 [1,3,0,7,0,9,0,0,0,5,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step131261 : Forces 13 101 11 [1,3,10,7,0,9,0,0,0,5,6,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step131262 : Forces 13 101 11 [1,3,0,7,10,9,0,0,0,5,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x329a239cc24418820c2),(1666,p 0x9a239ce),(3334,p 0x2239ce)] ?_
  decide +kernel

theorem step296896 : Forces 13 101 13 [1,3,0,7,0,9,10,0,0,5,6,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step296897 : Forces 13 101 13 [1,3,12,7,0,9,10,0,0,5,6,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step296898 : Forces 13 101 13 [1,3,0,7,12,9,10,0,0,5,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step416558 : Forces 13 101 15 [1,3,0,7,0,9,10,12,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step416559 : Forces 13 101 15 [1,3,14,7,0,9,10,12,0,5,6,2] [] Required := by
  refine priced 5 [(1,p 0x1925281a2948)] ?_
  decide +kernel

theorem step437476 : Forces 13 101 16 [1,3,0,7,14,9,10,12,0,5,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437477 : Forces 13 101 16 [1,3,15,7,14,9,10,12,0,5,6,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step437478 : Forces 13 101 16 [1,3,0,7,14,9,10,12,15,5,6,2] [] Required := by
  refine collision 3 7 7 12 40 ?_
  decide +kernel

theorem step416560 : Forces 13 101 15 [1,3,0,7,14,9,10,12,0,5,6,2] [] Required := by
  refine splitGap ?_ step437476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437477⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437478⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416561 : Forces 13 101 15 [1,3,0,7,0,9,10,12,14,5,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step374103 : Forces 13 101 14 [1,3,0,7,0,9,10,12,0,5,6,2] [] Required := by
  refine splitGap ?_ step416558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416559⟩, True.intro⟩, step416560⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416561⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296899 : Forces 13 101 13 [1,3,0,7,0,9,10,12,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step374103
  decide +kernel

theorem step296900 : Forces 13 101 13 [1,3,0,7,0,9,10,0,12,5,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x1521071a314824418820c2),(3333,p 0x8420294a)] ?_
  decide +kernel

theorem step205997 : Forces 13 101 12 [1,3,0,7,0,9,10,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step296896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296897⟩, True.intro⟩, step296898⟩, True.intro⟩, True.intro⟩, step296899⟩, step296900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131263 : Forces 13 101 11 [1,3,0,7,0,9,10,0,0,5,6,2] [] Required := by
  refine advance 9 11 ?_ step205997
  decide +kernel

theorem step296901 : Forces 13 101 13 [1,3,0,7,0,9,0,10,0,5,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step296902 : Forces 13 101 13 [1,3,12,7,0,9,0,10,0,5,6,2] [] Required := by
  refine priced 10 [(1,p 0xc9494111ce61a3148),(2,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step296903 : Forces 13 101 13 [1,3,0,7,12,9,0,10,0,5,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x1929282239cc24418820c2),(5000,p 0x39ce)] ?_
  decide +kernel

theorem step416562 : Forces 13 101 15 [1,3,0,7,0,9,12,10,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step416563 : Forces 13 101 15 [1,3,14,7,0,9,12,10,0,5,6,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step416564 : Forces 13 101 15 [1,3,0,7,14,9,12,10,0,5,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step416565 : Forces 13 101 15 [1,3,0,7,0,9,12,10,14,5,6,2] [] Required := by
  refine priced 6 [(1,p 0x1a314824418820c2)] ?_
  decide +kernel

theorem step374104 : Forces 13 101 14 [1,3,0,7,0,9,12,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step416562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416563⟩, True.intro⟩, step416564⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416565⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296904 : Forces 13 101 13 [1,3,0,7,0,9,12,10,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step374104
  decide +kernel

theorem step296905 : Forces 13 101 13 [1,3,0,7,0,9,0,10,12,5,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x111ce61a314824418820c2),(3333,p 0x739c294a)] ?_
  decide +kernel

theorem step205998 : Forces 13 101 12 [1,3,0,7,0,9,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step296901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296902⟩, True.intro⟩, step296903⟩, True.intro⟩, step296904⟩, True.intro⟩, step296905⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131264 : Forces 13 101 11 [1,3,0,7,0,9,0,10,0,5,6,2] [] Required := by
  refine advance 9 11 ?_ step205998
  decide +kernel

theorem step131265 : Forces 13 101 11 [1,3,0,7,0,9,0,0,10,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x88e738529418c6)] ?_
  decide +kernel

theorem step72428 : Forces 13 101 10 [1,3,0,7,0,9,0,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step131260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131261⟩, True.intro⟩, step131262⟩, True.intro⟩, step131263⟩, step131264⟩, step131265⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131266 : Forces 13 101 11 [1,3,0,7,0,0,9,0,0,5,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step131267 : Forces 13 101 11 [1,3,10,7,0,0,9,0,0,5,6,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step296906 : Forces 13 101 13 [1,3,0,7,10,0,9,0,0,5,6,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step296907 : Forces 13 101 13 [1,3,12,7,10,0,9,0,0,5,6,2] [] Required := by
  refine priced 6 [(1,p 0xca64a0e4473143188)] ?_
  decide +kernel

theorem step416566 : Forces 13 101 15 [1,3,0,7,10,12,9,0,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step416567 : Forces 13 101 15 [1,3,14,7,10,12,9,0,0,5,6,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step437479 : Forces 13 101 16 [1,3,0,7,10,12,9,14,0,5,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437480 : Forces 13 101 16 [1,3,15,7,10,12,9,14,0,5,6,2] [] Required := by
  refine collision 1 5 5 8 35 ?_
  decide +kernel

theorem step437481 : Forces 13 101 16 [1,3,0,7,10,12,9,14,15,5,6,2] [] Required := by
  refine collision 3 6 7 9 29 ?_
  decide +kernel

theorem step416568 : Forces 13 101 15 [1,3,0,7,10,12,9,14,0,5,6,2] [] Required := by
  refine splitGap ?_ step437479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437480⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437481⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416569 : Forces 13 101 15 [1,3,0,7,10,12,9,0,14,5,6,2] [] Required := by
  refine priced 6 [(1,p 0x26420e24418820c2)] ?_
  decide +kernel

theorem step374105 : Forces 13 101 14 [1,3,0,7,10,12,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step416566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416567⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416568⟩, step416569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296908 : Forces 13 101 13 [1,3,0,7,10,12,9,0,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step374105
  decide +kernel

theorem step416570 : Forces 13 101 15 [1,3,0,7,10,0,9,12,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step416571 : Forces 13 101 15 [1,3,14,7,10,0,9,12,0,5,6,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step437482 : Forces 13 101 16 [1,3,0,7,10,14,9,12,0,5,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437483 : Forces 13 101 16 [1,3,15,7,10,14,9,12,0,5,6,2] [] Required := by
  refine collision 1 5 5 8 35 ?_
  decide +kernel

theorem step437484 : Forces 13 101 16 [1,3,0,7,10,14,9,12,15,5,6,2] [] Required := by
  refine collision 3 7 7 12 40 ?_
  decide +kernel

theorem step416572 : Forces 13 101 15 [1,3,0,7,10,14,9,12,0,5,6,2] [] Required := by
  refine splitGap ?_ step437482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437483⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437484⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437485 : Forces 13 101 16 [1,3,0,7,10,0,9,12,14,5,6,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step437486 : Forces 13 101 16 [1,3,15,7,10,0,9,12,14,5,6,2] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step437487 : Forces 13 101 16 [1,3,0,7,10,15,9,12,14,5,6,2] [] Required := by
  refine collision 4 6 8 11 25 ?_
  decide +kernel

theorem step416573 : Forces 13 101 15 [1,3,0,7,10,0,9,12,14,5,6,2] [] Required := by
  refine splitGap ?_ step437485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437486⟩, True.intro⟩, True.intro⟩, step437487⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374106 : Forces 13 101 14 [1,3,0,7,10,0,9,12,0,5,6,2] [] Required := by
  refine splitGap ?_ step416570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416571⟩, True.intro⟩, True.intro⟩, step416572⟩, True.intro⟩, True.intro⟩, step416573⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296909 : Forces 13 101 13 [1,3,0,7,10,0,9,12,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step374106
  decide +kernel

theorem step296910 : Forces 13 101 13 [1,3,0,7,10,0,9,0,12,5,6,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step205999 : Forces 13 101 12 [1,3,0,7,10,0,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step296906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296907⟩, True.intro⟩, True.intro⟩, step296908⟩, True.intro⟩, step296909⟩, step296910⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131268 : Forces 13 101 11 [1,3,0,7,10,0,9,0,0,5,6,2] [] Required := by
  refine advance 9 11 ?_ step205999
  decide +kernel

theorem step296911 : Forces 13 101 13 [1,3,0,7,0,10,9,0,0,5,6,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step296912 : Forces 13 101 13 [1,3,12,7,0,10,9,0,0,5,6,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step296913 : Forces 13 101 13 [1,3,0,7,12,10,9,0,0,5,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step416574 : Forces 13 101 15 [1,3,0,7,0,10,9,12,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step416575 : Forces 13 101 15 [1,3,14,7,0,10,9,12,0,5,6,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step416576 : Forces 13 101 15 [1,3,0,7,14,10,9,12,0,5,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step416577 : Forces 13 101 15 [1,3,0,7,0,10,9,12,14,5,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step374107 : Forces 13 101 14 [1,3,0,7,0,10,9,12,0,5,6,2] [] Required := by
  refine splitGap ?_ step416574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416575⟩, True.intro⟩, step416576⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416577⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296914 : Forces 13 101 13 [1,3,0,7,0,10,9,12,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step374107
  decide +kernel

theorem step296915 : Forces 13 101 13 [1,3,0,7,0,10,9,0,12,5,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x1521071a314824418820c2),(3333,p 0x8420294a)] ?_
  decide +kernel

theorem step206000 : Forces 13 101 12 [1,3,0,7,0,10,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step296911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296912⟩, True.intro⟩, step296913⟩, True.intro⟩, True.intro⟩, step296914⟩, step296915⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131269 : Forces 13 101 11 [1,3,0,7,0,10,9,0,0,5,6,2] [] Required := by
  refine advance 9 11 ?_ step206000
  decide +kernel

theorem step296916 : Forces 13 101 13 [1,3,0,7,0,0,9,10,0,5,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step296917 : Forces 13 101 13 [1,3,12,7,0,0,9,10,0,5,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step296918 : Forces 13 101 13 [1,3,0,7,12,0,9,10,0,5,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step416578 : Forces 13 101 15 [1,3,0,7,0,12,9,10,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step416579 : Forces 13 101 15 [1,3,14,7,0,12,9,10,0,5,6,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step416580 : Forces 13 101 15 [1,3,0,7,14,12,9,10,0,5,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step416581 : Forces 13 101 15 [1,3,0,7,0,12,9,10,14,5,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step374108 : Forces 13 101 14 [1,3,0,7,0,12,9,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step416578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416579⟩, True.intro⟩, step416580⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416581⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296919 : Forces 13 101 13 [1,3,0,7,0,12,9,10,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step374108
  decide +kernel

theorem step296920 : Forces 13 101 13 [1,3,0,7,0,0,9,10,12,5,6,2] [] Required := by
  refine priced 6 [(1,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step206001 : Forces 13 101 12 [1,3,0,7,0,0,9,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step296916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296917⟩, True.intro⟩, step296918⟩, step296919⟩, True.intro⟩, True.intro⟩, step296920⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131270 : Forces 13 101 11 [1,3,0,7,0,0,9,10,0,5,6,2] [] Required := by
  refine advance 9 11 ?_ step206001
  decide +kernel

theorem step131271 : Forces 13 101 11 [1,3,0,7,0,0,9,0,10,5,6,2] [] Required := by
  refine priced 10003 [(417,p 0x64a41c89e314824418820c2),(1250,p 0x4c841c79a314824418820c2),(2500,p 0x21081a294a)] ?_
  decide +kernel

theorem step72429 : Forces 13 101 10 [1,3,0,7,0,0,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step131266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131267⟩, True.intro⟩, step131268⟩, step131269⟩, True.intro⟩, step131270⟩, step131271⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131272 : Forces 13 101 11 [1,3,0,7,0,0,0,9,0,5,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step131273 : Forces 13 101 11 [1,3,10,7,0,0,0,9,0,5,6,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step296921 : Forces 13 101 13 [1,3,0,7,10,0,0,9,0,5,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step296922 : Forces 13 101 13 [1,3,12,7,10,0,0,9,0,5,6,2] [] Required := by
  refine priced 16 [(1,p 0xc9894113c63143188),(4,p 0x4c94a089e318a)] ?_
  decide +kernel

theorem step296923 : Forces 13 101 13 [1,3,0,7,10,12,0,9,0,5,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x1929282239cc24418820c2),(5000,p 0x39ce)] ?_
  decide +kernel

theorem step416582 : Forces 13 101 15 [1,3,0,7,10,0,12,9,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step416583 : Forces 13 101 15 [1,3,14,7,10,0,12,9,0,5,6,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step437488 : Forces 13 101 16 [1,3,0,7,10,14,12,9,0,5,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437489 : Forces 13 101 16 [1,3,15,7,10,14,12,9,0,5,6,2] [] Required := by
  refine collision 1 5 5 8 35 ?_
  decide +kernel

theorem step437490 : Forces 13 101 16 [1,3,0,7,10,14,12,9,15,5,6,2] [] Required := by
  refine collision 5 7 8 11 26 ?_
  decide +kernel

theorem step416584 : Forces 13 101 15 [1,3,0,7,10,14,12,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step437488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437489⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437490⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416585 : Forces 13 101 15 [1,3,0,7,10,0,12,9,14,5,6,2] [] Required := by
  refine priced 6 [(1,p 0x1e318a24418820c2)] ?_
  decide +kernel

theorem step374109 : Forces 13 101 14 [1,3,0,7,10,0,12,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step416582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416583⟩, True.intro⟩, True.intro⟩, step416584⟩, True.intro⟩, True.intro⟩, step416585⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296924 : Forces 13 101 13 [1,3,0,7,10,0,12,9,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step374109
  decide +kernel

theorem step296925 : Forces 13 101 13 [1,3,0,7,10,0,0,9,12,5,6,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step206002 : Forces 13 101 12 [1,3,0,7,10,0,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step296921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296922⟩, True.intro⟩, True.intro⟩, step296923⟩, step296924⟩, True.intro⟩, step296925⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131274 : Forces 13 101 11 [1,3,0,7,10,0,0,9,0,5,6,2] [] Required := by
  refine advance 9 11 ?_ step206002
  decide +kernel

theorem step296926 : Forces 13 101 13 [1,3,0,7,0,10,0,9,0,5,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step296927 : Forces 13 101 13 [1,3,12,7,0,10,0,9,0,5,6,2] [] Required := by
  refine priced 8 [(1,p 0x1931282241cc3c62902946),(2,p 0x739c294a),(1,p 0x39ce)] ?_
  decide +kernel

theorem step296928 : Forces 13 101 13 [1,3,0,7,12,10,0,9,0,5,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x1929282239cc24418820c2),(5000,p 0x39ce)] ?_
  decide +kernel

theorem step416586 : Forces 13 101 15 [1,3,0,7,0,10,12,9,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step416587 : Forces 13 101 15 [1,3,14,7,0,10,12,9,0,5,6,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step416588 : Forces 13 101 15 [1,3,0,7,14,10,12,9,0,5,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step416589 : Forces 13 101 15 [1,3,0,7,0,10,12,9,14,5,6,2] [] Required := by
  refine priced 6 [(1,p 0x1a314824418820c2)] ?_
  decide +kernel

theorem step374110 : Forces 13 101 14 [1,3,0,7,0,10,12,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step416586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416587⟩, True.intro⟩, step416588⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416589⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296929 : Forces 13 101 13 [1,3,0,7,0,10,12,9,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step374110
  decide +kernel

theorem step296930 : Forces 13 101 13 [1,3,0,7,0,10,0,9,12,5,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x111ce61a314824418820c2),(3333,p 0x739c294a)] ?_
  decide +kernel

theorem step206003 : Forces 13 101 12 [1,3,0,7,0,10,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step296926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296927⟩, True.intro⟩, step296928⟩, True.intro⟩, step296929⟩, True.intro⟩, step296930⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131275 : Forces 13 101 11 [1,3,0,7,0,10,0,9,0,5,6,2] [] Required := by
  refine advance 9 11 ?_ step206003
  decide +kernel

theorem step296931 : Forces 13 101 13 [1,3,0,7,0,0,10,9,0,5,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step296932 : Forces 13 101 13 [1,3,12,7,0,0,10,9,0,5,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step296933 : Forces 13 101 13 [1,3,0,7,12,0,10,9,0,5,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step416590 : Forces 13 101 15 [1,3,0,7,0,12,10,9,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step416591 : Forces 13 101 15 [1,3,14,7,0,12,10,9,0,5,6,2] [] Required := by
  refine priced 5 [(1,p 0x1925281a2948)] ?_
  decide +kernel

theorem step437491 : Forces 13 101 16 [1,3,0,7,14,12,10,9,0,5,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437492 : Forces 13 101 16 [1,3,15,7,14,12,10,9,0,5,6,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step437493 : Forces 13 101 16 [1,3,0,7,14,12,10,9,15,5,6,2] [] Required := by
  refine collision 4 6 8 11 26 ?_
  decide +kernel

theorem step416592 : Forces 13 101 15 [1,3,0,7,14,12,10,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step437491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437492⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437493⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416593 : Forces 13 101 15 [1,3,0,7,0,12,10,9,14,5,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step374111 : Forces 13 101 14 [1,3,0,7,0,12,10,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step416590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416591⟩, True.intro⟩, step416592⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296934 : Forces 13 101 13 [1,3,0,7,0,12,10,9,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step374111
  decide +kernel

theorem step296935 : Forces 13 101 13 [1,3,0,7,0,0,10,9,12,5,6,2] [] Required := by
  refine priced 6 [(1,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step206004 : Forces 13 101 12 [1,3,0,7,0,0,10,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step296931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296932⟩, True.intro⟩, step296933⟩, step296934⟩, True.intro⟩, True.intro⟩, step296935⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131276 : Forces 13 101 11 [1,3,0,7,0,0,10,9,0,5,6,2] [] Required := by
  refine advance 9 11 ?_ step206004
  decide +kernel

theorem step131277 : Forces 13 101 11 [1,3,0,7,0,0,0,9,10,5,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x79a294a)] ?_
  decide +kernel

theorem step72430 : Forces 13 101 10 [1,3,0,7,0,0,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step131272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131273⟩, True.intro⟩, step131274⟩, step131275⟩, step131276⟩, True.intro⟩, step131277⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72431 : Forces 13 101 10 [1,3,0,7,0,0,0,0,9,5,6,2] [] Required := by
  refine priced 3 [(1,p 0x9a279a29481c318818c2)] ?_
  decide +kernel

theorem step33627 : Forces 13 101 9 [1,3,0,7,0,0,0,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step72425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72426⟩, True.intro⟩, step72427⟩, step72428⟩, step72429⟩, step72430⟩, step72431⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14757 : Forces 13 101 8 [1,3,0,7,0,0,0,0,0,5,6,2] [] Required := by
  refine advance 10 12 ?_ step33627
  decide +kernel

end Pure13L101
