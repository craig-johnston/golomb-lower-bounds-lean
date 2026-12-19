import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step62585 : Forces 13 101 10 [1,3,0,0,5,0,7,0,0,0,2,6] [9] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step115306 : Forces 13 101 11 [1,3,9,0,5,0,7,0,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step115307 : Forces 13 101 11 [1,3,9,10,5,0,7,0,0,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step115308 : Forces 13 101 11 [1,3,9,0,5,10,7,0,0,0,2,6] [] Required := by
  refine priced 9999 [(476,p 0x19653250710830841478c41852082902),(2381,p 0x6534c841c2908)] ?_
  decide +kernel

theorem step183043 : Forces 13 101 12 [1,3,9,0,5,0,7,10,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step183044 : Forces 13 101 12 [1,3,9,11,5,0,7,10,0,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step183045 : Forces 13 101 12 [1,3,9,0,5,11,7,10,0,0,2,6] [] Required := by
  refine priced 10000 [(1667,p 0x6532528162106),(1666,p 0x174c94a02908),(1667,p 0x154c94a02108)] ?_
  decide +kernel

theorem step409244 : Forces 13 101 15 [1,3,9,0,5,0,7,10,11,0,2,6] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step409245 : Forces 13 101 15 [1,3,9,14,5,0,7,10,11,0,2,6] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step409246 : Forces 13 101 15 [1,3,9,0,5,14,7,10,11,0,2,6] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step409247 : Forces 13 101 15 [1,3,9,0,5,0,7,10,11,14,2,6] [] Required := by
  refine priced 1 [(1,p 0x63182108)] ?_
  decide +kernel

theorem step359232 : Forces 13 101 14 [1,3,9,0,5,0,7,10,11,0,2,6] [] Required := by
  refine splitGap ?_ step409244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409245⟩, True.intro⟩, step409246⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270816 : Forces 13 101 13 [1,3,9,0,5,0,7,10,11,0,2,6] [] Required := by
  refine advance 0 3 ?_ step359232
  decide +kernel

theorem step183046 : Forces 13 101 12 [1,3,9,0,5,0,7,10,11,0,2,6] [] Required := by
  refine advance 1 3 ?_ step270816
  decide +kernel

theorem step183047 : Forces 13 101 12 [1,3,9,0,5,0,7,10,0,11,2,6] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step115309 : Forces 13 101 11 [1,3,9,0,5,0,7,10,0,0,2,6] [] Required := by
  refine splitGap ?_ step183043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183044⟩, True.intro⟩, step183045⟩, True.intro⟩, True.intro⟩, step183046⟩, step183047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183048 : Forces 13 101 12 [1,3,9,0,5,0,7,0,10,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step183049 : Forces 13 101 12 [1,3,9,11,5,0,7,0,10,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step183050 : Forces 13 101 12 [1,3,9,0,5,11,7,0,10,0,2,6] [] Required := by
  refine priced 9999 [(833,p 0x64c524992838841868a41852082902),(2500,p 0x16a5084202108),(3334,p 0x4210)] ?_
  decide +kernel

theorem step409248 : Forces 13 101 15 [1,3,9,0,5,0,7,11,10,0,2,6] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step409249 : Forces 13 101 15 [1,3,9,14,5,0,7,11,10,0,2,6] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step409250 : Forces 13 101 15 [1,3,9,0,5,14,7,11,10,0,2,6] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step434430 : Forces 13 101 16 [1,3,9,0,5,0,7,11,10,14,2,6] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step434431 : Forces 13 101 16 [1,3,9,15,5,0,7,11,10,14,2,6] [] Required := by
  refine collision 1 5 8 12 32 ?_
  decide +kernel

theorem step434432 : Forces 13 101 16 [1,3,9,0,5,15,7,11,10,14,2,6] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step409251 : Forces 13 101 15 [1,3,9,0,5,0,7,11,10,14,2,6] [] Required := by
  refine splitGap ?_ step434430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434431⟩, True.intro⟩, step434432⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359233 : Forces 13 101 14 [1,3,9,0,5,0,7,11,10,0,2,6] [] Required := by
  refine splitGap ?_ step409248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409249⟩, True.intro⟩, step409250⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270817 : Forces 13 101 13 [1,3,9,0,5,0,7,11,10,0,2,6] [] Required := by
  refine advance 0 3 ?_ step359233
  decide +kernel

theorem step183051 : Forces 13 101 12 [1,3,9,0,5,0,7,11,10,0,2,6] [] Required := by
  refine advance 1 3 ?_ step270817
  decide +kernel

theorem step183052 : Forces 13 101 12 [1,3,9,0,5,0,7,0,10,11,2,6] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step115310 : Forces 13 101 11 [1,3,9,0,5,0,7,0,10,0,2,6] [] Required := by
  refine splitGap ?_ step183048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183049⟩, True.intro⟩, step183050⟩, True.intro⟩, step183051⟩, True.intro⟩, step183052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115311 : Forces 13 101 11 [1,3,9,0,5,0,7,0,0,10,2,6] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step62586 : Forces 13 101 10 [1,3,9,0,5,0,7,0,0,0,2,6] [] Required := by
  refine splitGap ?_ step115306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115307⟩, True.intro⟩, step115308⟩, True.intro⟩, step115309⟩, step115310⟩, step115311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62587 : Forces 13 101 10 [1,3,0,9,5,0,7,0,0,0,2,6] [] Required := by
  refine priced 10000 [(556,p 0x32cae4a0e4c831439882c518828c2),(555,p 0x32cae4a0e44831439882c518828c2),(556,p 0x174c8420318c)] ?_
  decide +kernel

theorem step115312 : Forces 13 101 11 [1,3,0,0,5,9,7,0,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step115313 : Forces 13 101 11 [1,3,10,0,5,9,7,0,0,0,2,6] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step183053 : Forces 13 101 12 [1,3,0,10,5,9,7,0,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step183054 : Forces 13 101 12 [1,3,11,10,5,9,7,0,0,0,2,6] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step183055 : Forces 13 101 12 [1,3,0,10,5,9,7,11,0,0,2,6] [] Required := by
  refine priced 33 [(2,p 0x65931281693894984a4a34618830c2),(3,p 0xca64a501c318818c2),(1,p 0x2e4a52)] ?_
  decide +kernel

theorem step270818 : Forces 13 101 13 [1,3,0,10,5,9,7,0,11,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step270819 : Forces 13 101 13 [1,3,12,10,5,9,7,0,11,0,2,6] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step270820 : Forces 13 101 13 [1,3,0,10,5,9,7,12,11,0,2,6] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c5205a8e34518828c2),(527,p 0x64c5245a902c518828c2)] ?_
  decide +kernel

theorem step270821 : Forces 13 101 13 [1,3,0,10,5,9,7,0,11,12,2,6] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step183056 : Forces 13 101 12 [1,3,0,10,5,9,7,0,11,0,2,6] [] Required := by
  refine splitGap ?_ step270818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270819⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270820⟩, True.intro⟩, step270821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183057 : Forces 13 101 12 [1,3,0,10,5,9,7,0,0,11,2,6] [] Required := by
  refine priced 10000 [(3333,p 0xaa2420e1c318818c2),(3334,p 0x264210)] ?_
  decide +kernel

theorem step115314 : Forces 13 101 11 [1,3,0,10,5,9,7,0,0,0,2,6] [] Required := by
  refine splitGap ?_ step183053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183054⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183055⟩, step183056⟩, step183057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183058 : Forces 13 101 12 [1,3,0,0,5,9,7,10,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step183059 : Forces 13 101 12 [1,3,11,0,5,9,7,10,0,0,2,6] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step183060 : Forces 13 101 12 [1,3,0,11,5,9,7,10,0,0,2,6] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step183061 : Forces 13 101 12 [1,3,0,0,5,9,7,10,11,0,2,6] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step183062 : Forces 13 101 12 [1,3,0,0,5,9,7,10,0,11,2,6] [] Required := by
  refine priced 9 [(1,p 0xb92940d1c318818c2),(2,p 0x992940b1c318818c2),(1,p 0x94a42908)] ?_
  decide +kernel

theorem step115315 : Forces 13 101 11 [1,3,0,0,5,9,7,10,0,0,2,6] [] Required := by
  refine splitGap ?_ step183058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183059⟩, step183060⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183061⟩, step183062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183063 : Forces 13 101 12 [1,3,0,0,5,9,7,0,10,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step183064 : Forces 13 101 12 [1,3,11,0,5,9,7,0,10,0,2,6] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step183065 : Forces 13 101 12 [1,3,0,11,5,9,7,0,10,0,2,6] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step183066 : Forces 13 101 12 [1,3,0,0,5,9,7,11,10,0,2,6] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step183067 : Forces 13 101 12 [1,3,0,0,5,9,7,0,10,11,2,6] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step115316 : Forces 13 101 11 [1,3,0,0,5,9,7,0,10,0,2,6] [] Required := by
  refine splitGap ?_ step183063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183064⟩, step183065⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183066⟩, True.intro⟩, step183067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115317 : Forces 13 101 11 [1,3,0,0,5,9,7,0,0,10,2,6] [] Required := by
  refine priced 10001 [(1429,p 0x2e990838d1c318818c2),(1428,p 0x26990838b1c318818c2),(1429,p 0x1321081618c6)] ?_
  decide +kernel

theorem step62588 : Forces 13 101 10 [1,3,0,0,5,9,7,0,0,0,2,6] [] Required := by
  refine splitGap ?_ step115312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115313⟩, step115314⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115315⟩, step115316⟩, step115317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115318 : Forces 13 101 11 [1,3,0,0,5,0,7,9,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step183068 : Forces 13 101 12 [1,3,10,0,5,0,7,9,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step183069 : Forces 13 101 12 [1,3,10,11,5,0,7,9,0,0,2,6] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step183070 : Forces 13 101 12 [1,3,10,0,5,11,7,9,0,0,2,6] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step270822 : Forces 13 101 13 [1,3,10,0,5,0,7,9,11,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step270823 : Forces 13 101 13 [1,3,10,12,5,0,7,9,11,0,2,6] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step270824 : Forces 13 101 13 [1,3,10,0,5,12,7,9,11,0,2,6] [] Required := by
  refine priced 2 [(1,p 0xb5282908)] ?_
  decide +kernel

theorem step270825 : Forces 13 101 13 [1,3,10,0,5,0,7,9,11,12,2,6] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step183071 : Forces 13 101 12 [1,3,10,0,5,0,7,9,11,0,2,6] [] Required := by
  refine splitGap ?_ step270822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270823⟩, True.intro⟩, step270824⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183072 : Forces 13 101 12 [1,3,10,0,5,0,7,9,0,11,2,6] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step115319 : Forces 13 101 11 [1,3,10,0,5,0,7,9,0,0,2,6] [] Required := by
  refine splitGap ?_ step183068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183069⟩, True.intro⟩, step183070⟩, True.intro⟩, True.intro⟩, step183071⟩, step183072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183073 : Forces 13 101 12 [1,3,0,10,5,0,7,9,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step183074 : Forces 13 101 12 [1,3,11,10,5,0,7,9,0,0,2,6] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step183075 : Forces 13 101 12 [1,3,0,10,5,11,7,9,0,0,2,6] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step183076 : Forces 13 101 12 [1,3,0,10,5,0,7,9,11,0,2,6] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step270826 : Forces 13 101 13 [1,3,0,10,5,0,7,9,0,11,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step270827 : Forces 13 101 13 [1,3,12,10,5,0,7,9,0,11,2,6] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step270828 : Forces 13 101 13 [1,3,0,10,5,12,7,9,0,11,2,6] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step270829 : Forces 13 101 13 [1,3,0,10,5,0,7,9,12,11,2,6] [] Required := by
  refine priced 10 [(1,p 0x44831439882c518828c2),(1,p 0x631818c6),(1,p 0x318c)] ?_
  decide +kernel

theorem step183077 : Forces 13 101 12 [1,3,0,10,5,0,7,9,0,11,2,6] [] Required := by
  refine splitGap ?_ step270826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270827⟩, True.intro⟩, True.intro⟩, step270828⟩, True.intro⟩, True.intro⟩, step270829⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115320 : Forces 13 101 11 [1,3,0,10,5,0,7,9,0,0,2,6] [] Required := by
  refine splitGap ?_ step183073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183074⟩, True.intro⟩, True.intro⟩, step183075⟩, True.intro⟩, True.intro⟩, step183076⟩, step183077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183078 : Forces 13 101 12 [1,3,0,0,5,10,7,9,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step183079 : Forces 13 101 12 [1,3,11,0,5,10,7,9,0,0,2,6] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step183080 : Forces 13 101 12 [1,3,0,11,5,10,7,9,0,0,2,6] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step270830 : Forces 13 101 13 [1,3,0,0,5,10,7,9,11,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step270831 : Forces 13 101 13 [1,3,12,0,5,10,7,9,11,0,2,6] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step270832 : Forces 13 101 13 [1,3,0,12,5,10,7,9,11,0,2,6] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step270833 : Forces 13 101 13 [1,3,0,0,5,10,7,9,11,12,2,6] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step183081 : Forces 13 101 12 [1,3,0,0,5,10,7,9,11,0,2,6] [] Required := by
  refine splitGap ?_ step270830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270831⟩, step270832⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270834 : Forces 13 101 13 [1,3,0,0,5,10,7,9,0,11,2,6] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step270835 : Forces 13 101 13 [1,3,12,0,5,10,7,9,0,11,2,6] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step270836 : Forces 13 101 13 [1,3,0,12,5,10,7,9,0,11,2,6] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step270837 : Forces 13 101 13 [1,3,0,0,5,10,7,9,12,11,2,6] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step183082 : Forces 13 101 12 [1,3,0,0,5,10,7,9,0,11,2,6] [] Required := by
  refine splitGap ?_ step270834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270835⟩, step270836⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270837⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115321 : Forces 13 101 11 [1,3,0,0,5,10,7,9,0,0,2,6] [] Required := by
  refine splitGap ?_ step183078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183079⟩, step183080⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183081⟩, step183082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183083 : Forces 13 101 12 [1,3,0,0,5,0,7,9,10,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step270838 : Forces 13 101 13 [1,3,11,0,5,0,7,9,10,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step270839 : Forces 13 101 13 [1,3,11,12,5,0,7,9,10,0,2,6] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step270840 : Forces 13 101 13 [1,3,11,0,5,12,7,9,10,0,2,6] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step270841 : Forces 13 101 13 [1,3,11,0,5,0,7,9,10,12,2,6] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step183084 : Forces 13 101 12 [1,3,11,0,5,0,7,9,10,0,2,6] [] Required := by
  refine splitGap ?_ step270838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270839⟩, True.intro⟩, step270840⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183085 : Forces 13 101 12 [1,3,0,11,5,0,7,9,10,0,2,6] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step183086 : Forces 13 101 12 [1,3,0,0,5,11,7,9,10,0,2,6] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step183087 : Forces 13 101 12 [1,3,0,0,5,0,7,9,10,11,2,6] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step115322 : Forces 13 101 11 [1,3,0,0,5,0,7,9,10,0,2,6] [] Required := by
  refine splitGap ?_ step183083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183084⟩, step183085⟩, True.intro⟩, step183086⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183088 : Forces 13 101 12 [1,3,0,0,5,0,7,9,0,10,2,6] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step183089 : Forces 13 101 12 [1,3,11,0,5,0,7,9,0,10,2,6] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step183090 : Forces 13 101 12 [1,3,0,11,5,0,7,9,0,10,2,6] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step183091 : Forces 13 101 12 [1,3,0,0,5,11,7,9,0,10,2,6] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step183092 : Forces 13 101 12 [1,3,0,0,5,0,7,9,11,10,2,6] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step115323 : Forces 13 101 11 [1,3,0,0,5,0,7,9,0,10,2,6] [] Required := by
  refine splitGap ?_ step183088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183089⟩, step183090⟩, True.intro⟩, step183091⟩, True.intro⟩, True.intro⟩, step183092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62589 : Forces 13 101 10 [1,3,0,0,5,0,7,9,0,0,2,6] [] Required := by
  refine splitGap ?_ step115318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115319⟩, step115320⟩, True.intro⟩, step115321⟩, True.intro⟩, True.intro⟩, step115322⟩, step115323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115324 : Forces 13 101 11 [1,3,0,0,5,0,7,0,9,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step183093 : Forces 13 101 12 [1,3,10,0,5,0,7,0,9,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step183094 : Forces 13 101 12 [1,3,10,11,5,0,7,0,9,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step270842 : Forces 13 101 13 [1,3,10,0,5,11,7,0,9,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step270843 : Forces 13 101 13 [1,3,10,12,5,11,7,0,9,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step434433 : Forces 13 101 16 [1,3,10,0,5,11,7,12,9,0,2,6] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434434 : Forces 13 101 16 [1,3,10,15,5,11,7,12,9,0,2,6] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step434435 : Forces 13 101 16 [1,3,10,0,5,11,7,12,9,15,2,6] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step409252 : Forces 13 101 15 [1,3,10,0,5,11,7,12,9,0,2,6] [] Required := by
  refine splitGap ?_ step434433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434434⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359234 : Forces 13 101 14 [1,3,10,0,5,11,7,12,9,0,2,6] [] Required := by
  refine advance 0 3 ?_ step409252
  decide +kernel

theorem step270844 : Forces 13 101 13 [1,3,10,0,5,11,7,12,9,0,2,6] [] Required := by
  refine advance 1 3 ?_ step359234
  decide +kernel

theorem step270845 : Forces 13 101 13 [1,3,10,0,5,11,7,0,9,12,2,6] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step183095 : Forces 13 101 12 [1,3,10,0,5,11,7,0,9,0,2,6] [] Required := by
  refine splitGap ?_ step270842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270843⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270844⟩, True.intro⟩, step270845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270846 : Forces 13 101 13 [1,3,10,0,5,0,7,11,9,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step270847 : Forces 13 101 13 [1,3,10,12,5,0,7,11,9,0,2,6] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step434436 : Forces 13 101 16 [1,3,10,0,5,12,7,11,9,0,2,6] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434437 : Forces 13 101 16 [1,3,10,15,5,12,7,11,9,0,2,6] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step434438 : Forces 13 101 16 [1,3,10,0,5,12,7,11,9,15,2,6] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step409253 : Forces 13 101 15 [1,3,10,0,5,12,7,11,9,0,2,6] [] Required := by
  refine splitGap ?_ step434436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359235 : Forces 13 101 14 [1,3,10,0,5,12,7,11,9,0,2,6] [] Required := by
  refine advance 0 3 ?_ step409253
  decide +kernel

theorem step270848 : Forces 13 101 13 [1,3,10,0,5,12,7,11,9,0,2,6] [] Required := by
  refine advance 1 3 ?_ step359235
  decide +kernel

theorem step270849 : Forces 13 101 13 [1,3,10,0,5,0,7,11,9,12,2,6] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step183096 : Forces 13 101 12 [1,3,10,0,5,0,7,11,9,0,2,6] [] Required := by
  refine splitGap ?_ step270846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270847⟩, True.intro⟩, step270848⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183097 : Forces 13 101 12 [1,3,10,0,5,0,7,0,9,11,2,6] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step115325 : Forces 13 101 11 [1,3,10,0,5,0,7,0,9,0,2,6] [] Required := by
  refine splitGap ?_ step183093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183094⟩, True.intro⟩, step183095⟩, True.intro⟩, step183096⟩, True.intro⟩, step183097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183098 : Forces 13 101 12 [1,3,0,10,5,0,7,0,9,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step183099 : Forces 13 101 12 [1,3,11,10,5,0,7,0,9,0,2,6] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step270850 : Forces 13 101 13 [1,3,0,10,5,11,7,0,9,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step270851 : Forces 13 101 13 [1,3,12,10,5,11,7,0,9,0,2,6] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step270852 : Forces 13 101 13 [1,3,0,10,5,11,7,12,9,0,2,6] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c5205a8e34518828c2),(527,p 0x64c5245a902c518828c2)] ?_
  decide +kernel

theorem step270853 : Forces 13 101 13 [1,3,0,10,5,11,7,0,9,12,2,6] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step183100 : Forces 13 101 12 [1,3,0,10,5,11,7,0,9,0,2,6] [] Required := by
  refine splitGap ?_ step270850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270852⟩, True.intro⟩, step270853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183101 : Forces 13 101 12 [1,3,0,10,5,0,7,11,9,0,2,6] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step270854 : Forces 13 101 13 [1,3,0,10,5,0,7,0,9,11,2,6] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step270855 : Forces 13 101 13 [1,3,12,10,5,0,7,0,9,11,2,6] [] Required := by
  refine collision 2 4 8 11 22 ?_
  decide +kernel

theorem step270856 : Forces 13 101 13 [1,3,0,10,5,12,7,0,9,11,2,6] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step270857 : Forces 13 101 13 [1,3,0,10,5,0,7,12,9,11,2,6] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step183102 : Forces 13 101 12 [1,3,0,10,5,0,7,0,9,11,2,6] [] Required := by
  refine splitGap ?_ step270854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270855⟩, True.intro⟩, True.intro⟩, step270856⟩, True.intro⟩, step270857⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115326 : Forces 13 101 11 [1,3,0,10,5,0,7,0,9,0,2,6] [] Required := by
  refine splitGap ?_ step183098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183099⟩, True.intro⟩, True.intro⟩, step183100⟩, True.intro⟩, step183101⟩, True.intro⟩, step183102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183103 : Forces 13 101 12 [1,3,0,0,5,10,7,0,9,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step183104 : Forces 13 101 12 [1,3,11,0,5,10,7,0,9,0,2,6] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step270858 : Forces 13 101 13 [1,3,0,11,5,10,7,0,9,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step270859 : Forces 13 101 13 [1,3,12,11,5,10,7,0,9,0,2,6] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step270860 : Forces 13 101 13 [1,3,0,11,5,10,7,12,9,0,2,6] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c5205a8e34518828c2),(527,p 0x64c5245a902c518828c2)] ?_
  decide +kernel

theorem step270861 : Forces 13 101 13 [1,3,0,11,5,10,7,0,9,12,2,6] [] Required := by
  refine priced 3 [(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step183105 : Forces 13 101 12 [1,3,0,11,5,10,7,0,9,0,2,6] [] Required := by
  refine splitGap ?_ step270858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270859⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270860⟩, True.intro⟩, step270861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270862 : Forces 13 101 13 [1,3,0,0,5,10,7,11,9,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step270863 : Forces 13 101 13 [1,3,12,0,5,10,7,11,9,0,2,6] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step270864 : Forces 13 101 13 [1,3,0,12,5,10,7,11,9,0,2,6] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step270865 : Forces 13 101 13 [1,3,0,0,5,10,7,11,9,12,2,6] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step183106 : Forces 13 101 12 [1,3,0,0,5,10,7,11,9,0,2,6] [] Required := by
  refine splitGap ?_ step270862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270863⟩, step270864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183107 : Forces 13 101 12 [1,3,0,0,5,10,7,0,9,11,2,6] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step115327 : Forces 13 101 11 [1,3,0,0,5,10,7,0,9,0,2,6] [] Required := by
  refine splitGap ?_ step183103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183104⟩, step183105⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183106⟩, True.intro⟩, step183107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183108 : Forces 13 101 12 [1,3,0,0,5,0,7,10,9,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step270866 : Forces 13 101 13 [1,3,11,0,5,0,7,10,9,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step270867 : Forces 13 101 13 [1,3,11,12,5,0,7,10,9,0,2,6] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step270868 : Forces 13 101 13 [1,3,11,0,5,12,7,10,9,0,2,6] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step270869 : Forces 13 101 13 [1,3,11,0,5,0,7,10,9,12,2,6] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step183109 : Forces 13 101 12 [1,3,11,0,5,0,7,10,9,0,2,6] [] Required := by
  refine splitGap ?_ step270866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270867⟩, True.intro⟩, step270868⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183110 : Forces 13 101 12 [1,3,0,11,5,0,7,10,9,0,2,6] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step270870 : Forces 13 101 13 [1,3,0,0,5,11,7,10,9,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step270871 : Forces 13 101 13 [1,3,12,0,5,11,7,10,9,0,2,6] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step270872 : Forces 13 101 13 [1,3,0,12,5,11,7,10,9,0,2,6] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step270873 : Forces 13 101 13 [1,3,0,0,5,11,7,10,9,12,2,6] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step183111 : Forces 13 101 12 [1,3,0,0,5,11,7,10,9,0,2,6] [] Required := by
  refine splitGap ?_ step270870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270871⟩, step270872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183112 : Forces 13 101 12 [1,3,0,0,5,0,7,10,9,11,2,6] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step115328 : Forces 13 101 11 [1,3,0,0,5,0,7,10,9,0,2,6] [] Required := by
  refine splitGap ?_ step183108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183109⟩, step183110⟩, True.intro⟩, step183111⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115329 : Forces 13 101 11 [1,3,0,0,5,0,7,0,9,10,2,6] [] Required := by
  refine priced 10002 [(370,p 0x64b41c890628f2c518828c2),(371,p 0x5c941c88e628f2c518828c2),(1111,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step62590 : Forces 13 101 10 [1,3,0,0,5,0,7,0,9,0,2,6] [] Required := by
  refine splitGap ?_ step115324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115325⟩, step115326⟩, True.intro⟩, step115327⟩, True.intro⟩, step115328⟩, True.intro⟩, step115329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115330 : Forces 13 101 11 [1,3,0,0,5,0,7,0,0,9,2,6] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step115331 : Forces 13 101 11 [1,3,10,0,5,0,7,0,0,9,2,6] [] Required := by
  refine priced 1 [(1,p 0x99084063182108)] ?_
  decide +kernel

theorem step115332 : Forces 13 101 11 [1,3,0,10,5,0,7,0,0,9,2,6] [] Required := by
  refine priced 9 [(1,p 0xcae4a0e44831439882c518828c2),(1,p 0x4c8420318c)] ?_
  decide +kernel

theorem step115333 : Forces 13 101 11 [1,3,0,0,5,10,7,0,0,9,2,6] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step115334 : Forces 13 101 11 [1,3,0,0,5,0,7,10,0,9,2,6] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step115335 : Forces 13 101 11 [1,3,0,0,5,0,7,0,10,9,2,6] [] Required := by
  refine priced 10002 [(370,p 0x64b41c890628f2c518828c2),(371,p 0x5c941c88e628f2c518828c2),(1111,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step62591 : Forces 13 101 10 [1,3,0,0,5,0,7,0,0,9,2,6] [] Required := by
  refine splitGap ?_ step115330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115331⟩, step115332⟩, True.intro⟩, step115333⟩, True.intro⟩, step115334⟩, step115335⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29416 : Forces 13 101 9 [1,3,0,0,5,0,7,0,0,0,2,6] [] Required := by
  refine splitGap ?_ step62585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62586⟩, step62587⟩, True.intro⟩, step62588⟩, True.intro⟩, step62589⟩, step62590⟩, step62591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13504 : Forces 13 101 8 [1,3,0,0,5,0,7,0,0,0,2,6] [] Required := by
  refine advance 10 12 ?_ step29416
  decide +kernel

end Pure13L101
