import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31188 : Forces 13 101 9 [1,0,0,6,0,0,4,0,0,7,2,3] [8] Required := by
  refine priced 18 [(1,p 0x32c9283934472905962882),(1,p 0x3299283913c62904922082),(1,p 0x26990838f34529038e1882)] ?_
  decide +kernel

theorem step31189 : Forces 13 101 9 [1,8,0,6,0,0,4,0,0,7,2,3] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step31190 : Forces 13 101 9 [1,0,8,6,0,0,4,0,0,7,2,3] [] Required := by
  refine priced 10002 [(323,p 0x1964c41c9a239481ca3162882),(322,p 0x195c941c89e314814a3122082),(484,p 0x194c841c89e314814a3122082),(484,p 0x9a2420e3cb14a40e1882),(322,p 0x26890838f14a50a1082)] ?_
  decide +kernel

theorem step31191 : Forces 13 101 9 [1,0,0,6,8,0,4,0,0,7,2,3] [] Required := by
  refine priced 20 [(1,p 0x1964b41c89062873106962882),(1,p 0x194c941c88e62873105922082),(1,p 0x26890838731838a1082),(2,p 0x990840631838a1082)] ?_
  decide +kernel

theorem step31192 : Forces 13 101 9 [1,0,0,6,0,8,4,0,0,7,2,3] [] Required := by
  refine collision 5 7 9 12 12 ?_
  decide +kernel

theorem step31193 : Forces 13 101 9 [1,0,0,6,0,0,4,8,0,7,2,3] [] Required := by
  refine collision 6 8 9 12 12 ?_
  decide +kernel

theorem step31194 : Forces 13 101 9 [1,0,0,6,0,0,4,0,8,7,2,3] [] Required := by
  refine priced 9998 [(204,p 0xc9683934472905962882),(204,p 0xc9683934472905922082),(204,p 0xc9683913c72905922082),(408,p 0x990838f34529048e1882),(1837,p 0x10840f2c529048a1082)] ?_
  decide +kernel

theorem step14176 : Forces 13 101 8 [1,0,0,6,0,0,4,0,0,7,2,3] [] Required := by
  refine splitGap ?_ step31188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31189⟩, step31190⟩, True.intro⟩, step31191⟩, step31192⟩, True.intro⟩, step31193⟩, step31194⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14177 : Forces 13 101 8 [1,0,0,0,6,0,4,0,0,0,2,3] [7] Required := by
  refine priced 18 [(1,p 0xcb2c92839320c51e5962882),(1,p 0xcb299283911cc51a4922082),(1,p 0xca6990838f18c51638e1882)] ?_
  decide +kernel

theorem step66079 : Forces 13 101 10 [1,7,0,0,6,0,4,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step121241 : Forces 13 101 11 [1,7,9,0,6,0,4,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step121242 : Forces 13 101 11 [1,7,9,10,6,0,4,0,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step121243 : Forces 13 101 11 [1,7,9,0,6,10,4,0,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step193266 : Forces 13 101 12 [1,7,9,0,6,0,4,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step193267 : Forces 13 101 12 [1,7,9,11,6,0,4,10,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step193268 : Forces 13 101 12 [1,7,9,0,6,11,4,10,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step281699 : Forces 13 101 13 [1,7,9,0,6,0,4,10,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step281700 : Forces 13 101 13 [1,7,9,12,6,0,4,10,11,0,2,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step281701 : Forces 13 101 13 [1,7,9,0,6,12,4,10,11,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step281702 : Forces 13 101 13 [1,7,9,0,6,0,4,10,11,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step193269 : Forces 13 101 12 [1,7,9,0,6,0,4,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step281699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step281700⟩, True.intro⟩, step281701⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193270 : Forces 13 101 12 [1,7,9,0,6,0,4,10,0,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step121244 : Forces 13 101 11 [1,7,9,0,6,0,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step193266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step193267⟩, True.intro⟩, step193268⟩, True.intro⟩, True.intro⟩, step193269⟩, step193270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193271 : Forces 13 101 12 [1,7,9,0,6,0,4,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step193272 : Forces 13 101 12 [1,7,9,11,6,0,4,0,10,0,2,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step193273 : Forces 13 101 12 [1,7,9,0,6,11,4,0,10,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step281703 : Forces 13 101 13 [1,7,9,0,6,0,4,11,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step281704 : Forces 13 101 13 [1,7,9,12,6,0,4,11,10,0,2,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step281705 : Forces 13 101 13 [1,7,9,0,6,12,4,11,10,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step281706 : Forces 13 101 13 [1,7,9,0,6,0,4,11,10,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step193274 : Forces 13 101 12 [1,7,9,0,6,0,4,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step281703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step281704⟩, True.intro⟩, step281705⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193275 : Forces 13 101 12 [1,7,9,0,6,0,4,0,10,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step121245 : Forces 13 101 11 [1,7,9,0,6,0,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step193271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step193272⟩, True.intro⟩, step193273⟩, True.intro⟩, step193274⟩, True.intro⟩, step193275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193276 : Forces 13 101 12 [1,7,9,0,6,0,4,0,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step193277 : Forces 13 101 12 [1,7,9,11,6,0,4,0,0,10,2,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step193278 : Forces 13 101 12 [1,7,9,0,6,11,4,0,0,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step193279 : Forces 13 101 12 [1,7,9,0,6,0,4,11,0,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step193280 : Forces 13 101 12 [1,7,9,0,6,0,4,0,11,10,2,3] [] Required := by
  refine priced 3 [(1,p 0x990838f18c5162106)] ?_
  decide +kernel

theorem step121246 : Forces 13 101 11 [1,7,9,0,6,0,4,0,0,10,2,3] [] Required := by
  refine splitGap ?_ step193276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step193277⟩, True.intro⟩, step193278⟩, True.intro⟩, step193279⟩, step193280⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66080 : Forces 13 101 10 [1,7,9,0,6,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step121241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121242⟩, True.intro⟩, step121243⟩, True.intro⟩, step121244⟩, step121245⟩, step121246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121247 : Forces 13 101 11 [1,7,0,9,6,0,4,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step121248 : Forces 13 101 11 [1,7,10,9,6,0,4,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x32ca64a0e4473143188)] ?_
  decide +kernel

theorem step193281 : Forces 13 101 12 [1,7,0,9,6,10,4,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step193282 : Forces 13 101 12 [1,7,11,9,6,10,4,0,0,0,2,3] [] Required := by
  refine collision 2 4 4 7 20 ?_
  decide +kernel

theorem step193283 : Forces 13 101 12 [1,7,0,9,6,10,4,11,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step281707 : Forces 13 101 13 [1,7,0,9,6,10,4,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step281708 : Forces 13 101 13 [1,7,12,9,6,10,4,0,11,0,2,3] [] Required := by
  refine collision 0 3 4 7 20 ?_
  decide +kernel

theorem step281709 : Forces 13 101 13 [1,7,0,9,6,10,4,12,11,0,2,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step281710 : Forces 13 101 13 [1,7,0,9,6,10,4,0,11,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step193284 : Forces 13 101 12 [1,7,0,9,6,10,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step281707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281709⟩, True.intro⟩, step281710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193285 : Forces 13 101 12 [1,7,0,9,6,10,4,0,0,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step121249 : Forces 13 101 11 [1,7,0,9,6,10,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step193281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193282⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193283⟩, step193284⟩, step193285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193286 : Forces 13 101 12 [1,7,0,9,6,0,4,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step281711 : Forces 13 101 13 [1,7,11,9,6,0,4,10,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step281712 : Forces 13 101 13 [1,7,11,9,6,12,4,10,0,0,2,3] [] Required := by
  refine collision 2 5 5 8 26 ?_
  decide +kernel

theorem step281713 : Forces 13 101 13 [1,7,11,9,6,0,4,10,12,0,2,3] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step281714 : Forces 13 101 13 [1,7,11,9,6,0,4,10,0,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step193287 : Forces 13 101 12 [1,7,11,9,6,0,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step281711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281712⟩, True.intro⟩, True.intro⟩, step281713⟩, step281714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193288 : Forces 13 101 12 [1,7,0,9,6,11,4,10,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step281715 : Forces 13 101 13 [1,7,0,9,6,0,4,10,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step281716 : Forces 13 101 13 [1,7,12,9,6,0,4,10,11,0,2,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step281717 : Forces 13 101 13 [1,7,0,9,6,12,4,10,11,0,2,3] [] Required := by
  refine priced 23 [(1,p 0xc98a48c520628e3c618830c2),(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step281718 : Forces 13 101 13 [1,7,0,9,6,0,4,10,11,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step193289 : Forces 13 101 12 [1,7,0,9,6,0,4,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step281715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281716⟩, True.intro⟩, True.intro⟩, step281717⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281719 : Forces 13 101 13 [1,7,0,9,6,0,4,10,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step449562 : Forces 13 101 18 [1,7,12,9,6,0,4,10,0,11,2,3] [17] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step449563 : Forces 13 101 18 [1,7,12,9,6,17,4,10,0,11,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step449564 : Forces 13 101 18 [1,7,12,9,6,0,4,10,17,11,2,3] [] Required := by
  refine collision 1 4 8 10 28 ?_
  decide +kernel

theorem step445736 : Forces 13 101 17 [1,7,12,9,6,0,4,10,0,11,2,3] [] Required := by
  refine splitGap ?_ step449562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449563⟩, True.intro⟩, True.intro⟩, step449564⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435752 : Forces 13 101 16 [1,7,12,9,6,0,4,10,0,11,2,3] [] Required := by
  refine advance 9 12 ?_ step445736
  decide +kernel

theorem step411975 : Forces 13 101 15 [1,7,12,9,6,0,4,10,0,11,2,3] [] Required := by
  refine advance 3 5 ?_ step435752
  decide +kernel

theorem step364716 : Forces 13 101 14 [1,7,12,9,6,0,4,10,0,11,2,3] [] Required := by
  refine advance 6 8 ?_ step411975
  decide +kernel

theorem step281720 : Forces 13 101 13 [1,7,12,9,6,0,4,10,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step364716
  decide +kernel

theorem step281721 : Forces 13 101 13 [1,7,0,9,6,12,4,10,0,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step281722 : Forces 13 101 13 [1,7,0,9,6,0,4,10,12,11,2,3] [] Required := by
  refine priced 100 [(1,p 0x4c831441883c718828c2),(8,p 0x4c831439882c518828c2),(1,p 0x44831439882c518828c2),(1,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step193290 : Forces 13 101 12 [1,7,0,9,6,0,4,10,0,11,2,3] [] Required := by
  refine splitGap ?_ step281719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281720⟩, True.intro⟩, True.intro⟩, step281721⟩, True.intro⟩, True.intro⟩, step281722⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121250 : Forces 13 101 11 [1,7,0,9,6,0,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step193286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193287⟩, True.intro⟩, True.intro⟩, step193288⟩, True.intro⟩, True.intro⟩, step193289⟩, step193290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193291 : Forces 13 101 12 [1,7,0,9,6,0,4,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step281723 : Forces 13 101 13 [1,7,11,9,6,0,4,0,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step281724 : Forces 13 101 13 [1,7,11,9,6,12,4,0,10,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step281725 : Forces 13 101 13 [1,7,11,9,6,0,4,12,10,0,2,3] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step281726 : Forces 13 101 13 [1,7,11,9,6,0,4,0,10,12,2,3] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step193292 : Forces 13 101 12 [1,7,11,9,6,0,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step281723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281724⟩, True.intro⟩, step281725⟩, True.intro⟩, step281726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193293 : Forces 13 101 12 [1,7,0,9,6,11,4,0,10,0,2,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step193294 : Forces 13 101 12 [1,7,0,9,6,0,4,11,10,0,2,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step281727 : Forces 13 101 13 [1,7,0,9,6,0,4,0,10,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step281728 : Forces 13 101 13 [1,7,12,9,6,0,4,0,10,11,2,3] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step281729 : Forces 13 101 13 [1,7,0,9,6,12,4,0,10,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step281730 : Forces 13 101 13 [1,7,0,9,6,0,4,12,10,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step193295 : Forces 13 101 12 [1,7,0,9,6,0,4,0,10,11,2,3] [] Required := by
  refine splitGap ?_ step281727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281728⟩, True.intro⟩, True.intro⟩, step281729⟩, True.intro⟩, step281730⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121251 : Forces 13 101 11 [1,7,0,9,6,0,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step193291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193292⟩, True.intro⟩, True.intro⟩, step193293⟩, True.intro⟩, step193294⟩, True.intro⟩, step193295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121252 : Forces 13 101 11 [1,7,0,9,6,0,4,0,0,10,2,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step66081 : Forces 13 101 10 [1,7,0,9,6,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step121247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121248⟩, True.intro⟩, True.intro⟩, step121249⟩, True.intro⟩, step121250⟩, step121251⟩, step121252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121253 : Forces 13 101 11 [1,7,0,0,6,9,4,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step193296 : Forces 13 101 12 [1,7,10,0,6,9,4,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19659250712830841478a41852082902),(1,p 0xcb2992838841868841842082102),(1,p 0x6534c841c2908)] ?_
  decide +kernel

theorem step193297 : Forces 13 101 12 [1,7,10,11,6,9,4,0,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step193298 : Forces 13 101 12 [1,7,10,0,6,9,4,11,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step281731 : Forces 13 101 13 [1,7,10,0,6,9,4,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step281732 : Forces 13 101 13 [1,7,10,12,6,9,4,0,11,0,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step411976 : Forces 13 101 15 [1,7,10,0,6,9,4,12,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411977 : Forces 13 101 15 [1,7,10,14,6,9,4,12,11,0,2,3] [] Required := by
  refine collision 1 4 4 8 31 ?_
  decide +kernel

theorem step411978 : Forces 13 101 15 [1,7,10,0,6,9,4,12,11,14,2,3] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step364717 : Forces 13 101 14 [1,7,10,0,6,9,4,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step411976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411977⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281733 : Forces 13 101 13 [1,7,10,0,6,9,4,12,11,0,2,3] [] Required := by
  refine advance 5 7 ?_ step364717
  decide +kernel

theorem step281734 : Forces 13 101 13 [1,7,10,0,6,9,4,0,11,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step193299 : Forces 13 101 12 [1,7,10,0,6,9,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step281731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step281732⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281733⟩, True.intro⟩, step281734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193300 : Forces 13 101 12 [1,7,10,0,6,9,4,0,0,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step121254 : Forces 13 101 11 [1,7,10,0,6,9,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step193296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step193297⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193298⟩, step193299⟩, step193300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193301 : Forces 13 101 12 [1,7,0,10,6,9,4,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step193302 : Forces 13 101 12 [1,7,11,10,6,9,4,0,0,0,2,3] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step193303 : Forces 13 101 12 [1,7,0,10,6,9,4,11,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step281735 : Forces 13 101 13 [1,7,0,10,6,9,4,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step281736 : Forces 13 101 13 [1,7,12,10,6,9,4,0,11,0,2,3] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step281737 : Forces 13 101 13 [1,7,0,10,6,9,4,12,11,0,2,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step281738 : Forces 13 101 13 [1,7,0,10,6,9,4,0,11,12,2,3] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step193304 : Forces 13 101 12 [1,7,0,10,6,9,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step281735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281737⟩, True.intro⟩, step281738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193305 : Forces 13 101 12 [1,7,0,10,6,9,4,0,0,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step121255 : Forces 13 101 11 [1,7,0,10,6,9,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step193301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193302⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193303⟩, step193304⟩, step193305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193306 : Forces 13 101 12 [1,7,0,0,6,9,4,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step193307 : Forces 13 101 12 [1,7,11,0,6,9,4,10,0,0,2,3] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step281739 : Forces 13 101 13 [1,7,0,11,6,9,4,10,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step281740 : Forces 13 101 13 [1,7,12,11,6,9,4,10,0,0,2,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step281741 : Forces 13 101 13 [1,7,0,11,6,9,4,10,12,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step281742 : Forces 13 101 13 [1,7,0,11,6,9,4,10,0,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step193308 : Forces 13 101 12 [1,7,0,11,6,9,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step281739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281740⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281741⟩, step281742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281743 : Forces 13 101 13 [1,7,0,0,6,9,4,10,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step281744 : Forces 13 101 13 [1,7,12,0,6,9,4,10,11,0,2,3] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step281745 : Forces 13 101 13 [1,7,0,12,6,9,4,10,11,0,2,3] [] Required := by
  refine priced 23 [(1,p 0xc98a48c520628e3c618830c2),(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step281746 : Forces 13 101 13 [1,7,0,0,6,9,4,10,11,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step193309 : Forces 13 101 12 [1,7,0,0,6,9,4,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step281743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281744⟩, step281745⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193310 : Forces 13 101 12 [1,7,0,0,6,9,4,10,0,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step121256 : Forces 13 101 11 [1,7,0,0,6,9,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step193306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193307⟩, step193308⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193309⟩, step193310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193311 : Forces 13 101 12 [1,7,0,0,6,9,4,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step193312 : Forces 13 101 12 [1,7,11,0,6,9,4,0,10,0,2,3] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step281747 : Forces 13 101 13 [1,7,0,11,6,9,4,0,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step281748 : Forces 13 101 13 [1,7,12,11,6,9,4,0,10,0,2,3] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step281749 : Forces 13 101 13 [1,7,0,11,6,9,4,12,10,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step281750 : Forces 13 101 13 [1,7,0,11,6,9,4,0,10,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step193313 : Forces 13 101 12 [1,7,0,11,6,9,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step281747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281749⟩, True.intro⟩, step281750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193314 : Forces 13 101 12 [1,7,0,0,6,9,4,11,10,0,2,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step193315 : Forces 13 101 12 [1,7,0,0,6,9,4,0,10,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step121257 : Forces 13 101 11 [1,7,0,0,6,9,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step193311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193312⟩, step193313⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193314⟩, True.intro⟩, step193315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121258 : Forces 13 101 11 [1,7,0,0,6,9,4,0,0,10,2,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step66082 : Forces 13 101 10 [1,7,0,0,6,9,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step121253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121254⟩, step121255⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121256⟩, step121257⟩, step121258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121259 : Forces 13 101 11 [1,7,0,0,6,0,4,9,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step193316 : Forces 13 101 12 [1,7,10,0,6,0,4,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step193317 : Forces 13 101 12 [1,7,10,11,6,0,4,9,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step193318 : Forces 13 101 12 [1,7,10,0,6,11,4,9,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step281751 : Forces 13 101 13 [1,7,10,0,6,0,4,9,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step281752 : Forces 13 101 13 [1,7,10,12,6,0,4,9,11,0,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step281753 : Forces 13 101 13 [1,7,10,0,6,12,4,9,11,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step281754 : Forces 13 101 13 [1,7,10,0,6,0,4,9,11,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step193319 : Forces 13 101 12 [1,7,10,0,6,0,4,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step281751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step281752⟩, True.intro⟩, step281753⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193320 : Forces 13 101 12 [1,7,10,0,6,0,4,9,0,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step121260 : Forces 13 101 11 [1,7,10,0,6,0,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step193316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step193317⟩, True.intro⟩, step193318⟩, True.intro⟩, True.intro⟩, step193319⟩, step193320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193321 : Forces 13 101 12 [1,7,0,10,6,0,4,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step281755 : Forces 13 101 13 [1,7,11,10,6,0,4,9,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step281756 : Forces 13 101 13 [1,7,11,10,6,12,4,9,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step281757 : Forces 13 101 13 [1,7,11,10,6,0,4,9,12,0,2,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step435753 : Forces 13 101 16 [1,7,11,10,6,0,4,9,0,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step435754 : Forces 13 101 16 [1,7,11,10,6,15,4,9,0,12,2,3] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step435755 : Forces 13 101 16 [1,7,11,10,6,0,4,9,15,12,2,3] [] Required := by
  refine collision 0 4 8 11 29 ?_
  decide +kernel

theorem step411979 : Forces 13 101 15 [1,7,11,10,6,0,4,9,0,12,2,3] [] Required := by
  refine splitGap ?_ step435753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435754⟩, True.intro⟩, True.intro⟩, step435755⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364718 : Forces 13 101 14 [1,7,11,10,6,0,4,9,0,12,2,3] [] Required := by
  refine advance 9 11 ?_ step411979
  decide +kernel

theorem step281758 : Forces 13 101 13 [1,7,11,10,6,0,4,9,0,12,2,3] [] Required := by
  refine advance 6 8 ?_ step364718
  decide +kernel

theorem step193322 : Forces 13 101 12 [1,7,11,10,6,0,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step281755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281756⟩, True.intro⟩, True.intro⟩, step281757⟩, step281758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281759 : Forces 13 101 13 [1,7,0,10,6,11,4,9,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step281760 : Forces 13 101 13 [1,7,12,10,6,11,4,9,0,0,2,3] [] Required := by
  refine collision 0 4 4 8 30 ?_
  decide +kernel

theorem step281761 : Forces 13 101 13 [1,7,0,10,6,11,4,9,12,0,2,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step281762 : Forces 13 101 13 [1,7,0,10,6,11,4,9,0,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step193323 : Forces 13 101 12 [1,7,0,10,6,11,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step281759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281761⟩, step281762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281763 : Forces 13 101 13 [1,7,0,10,6,0,4,9,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step281764 : Forces 13 101 13 [1,7,12,10,6,0,4,9,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step281765 : Forces 13 101 13 [1,7,0,10,6,12,4,9,11,0,2,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step281766 : Forces 13 101 13 [1,7,0,10,6,0,4,9,11,12,2,3] [] Required := by
  refine priced 4999 [(345,p 0x4c8314418834518828c2),(172,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step193324 : Forces 13 101 12 [1,7,0,10,6,0,4,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step281763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281764⟩, True.intro⟩, True.intro⟩, step281765⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193325 : Forces 13 101 12 [1,7,0,10,6,0,4,9,0,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step121261 : Forces 13 101 11 [1,7,0,10,6,0,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step193321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193322⟩, True.intro⟩, True.intro⟩, step193323⟩, True.intro⟩, True.intro⟩, step193324⟩, step193325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193326 : Forces 13 101 12 [1,7,0,0,6,10,4,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step193327 : Forces 13 101 12 [1,7,11,0,6,10,4,9,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0xca64a502527162106)] ?_
  decide +kernel

theorem step281767 : Forces 13 101 13 [1,7,0,11,6,10,4,9,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step281768 : Forces 13 101 13 [1,7,12,11,6,10,4,9,0,0,2,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step281769 : Forces 13 101 13 [1,7,0,11,6,10,4,9,12,0,2,3] [] Required := by
  refine priced 23 [(1,p 0xc98a48c520628e3c618830c2),(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step281770 : Forces 13 101 13 [1,7,0,11,6,10,4,9,0,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step193328 : Forces 13 101 12 [1,7,0,11,6,10,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step281767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281768⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281769⟩, step281770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193329 : Forces 13 101 12 [1,7,0,0,6,10,4,9,11,0,2,3] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step193330 : Forces 13 101 12 [1,7,0,0,6,10,4,9,0,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step121262 : Forces 13 101 11 [1,7,0,0,6,10,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step193326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193327⟩, step193328⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193329⟩, step193330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193331 : Forces 13 101 12 [1,7,0,0,6,0,4,9,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step193332 : Forces 13 101 12 [1,7,11,0,6,0,4,9,10,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step281771 : Forces 13 101 13 [1,7,0,11,6,0,4,9,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step281772 : Forces 13 101 13 [1,7,12,11,6,0,4,9,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step281773 : Forces 13 101 13 [1,7,0,11,6,12,4,9,10,0,2,3] [] Required := by
  refine priced 23 [(1,p 0xc98a48c520628e3c618830c2),(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step281774 : Forces 13 101 13 [1,7,0,11,6,0,4,9,10,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step193333 : Forces 13 101 12 [1,7,0,11,6,0,4,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step281771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281772⟩, True.intro⟩, True.intro⟩, step281773⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281775 : Forces 13 101 13 [1,7,0,0,6,11,4,9,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step281776 : Forces 13 101 13 [1,7,12,0,6,11,4,9,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step281777 : Forces 13 101 13 [1,7,0,12,6,11,4,9,10,0,2,3] [] Required := by
  refine priced 23 [(1,p 0xc98a48c520628e3c618830c2),(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step281778 : Forces 13 101 13 [1,7,0,0,6,11,4,9,10,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step193334 : Forces 13 101 12 [1,7,0,0,6,11,4,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step281775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281776⟩, step281777⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193335 : Forces 13 101 12 [1,7,0,0,6,0,4,9,10,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step121263 : Forces 13 101 11 [1,7,0,0,6,0,4,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step193331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193332⟩, step193333⟩, True.intro⟩, step193334⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193336 : Forces 13 101 12 [1,7,0,0,6,0,4,9,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step411980 : Forces 13 101 15 [1,7,11,0,6,0,4,9,0,10,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step445737 : Forces 13 101 17 [1,7,11,14,6,0,4,9,0,10,2,3] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step445738 : Forces 13 101 17 [1,7,11,14,6,16,4,9,0,10,2,3] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step445739 : Forces 13 101 17 [1,7,11,14,6,0,4,9,16,10,2,3] [] Required := by
  refine collision 2 5 8 12 31 ?_
  decide +kernel

theorem step435756 : Forces 13 101 16 [1,7,11,14,6,0,4,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step445737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445738⟩, True.intro⟩, True.intro⟩, step445739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411981 : Forces 13 101 15 [1,7,11,14,6,0,4,9,0,10,2,3] [] Required := by
  refine advance 9 12 ?_ step435756
  decide +kernel

theorem step411982 : Forces 13 101 15 [1,7,11,0,6,14,4,9,0,10,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step445740 : Forces 13 101 17 [1,7,11,0,6,0,4,9,14,10,2,3] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step445741 : Forces 13 101 17 [1,7,11,16,6,0,4,9,14,10,2,3] [] Required := by
  refine collision 0 4 7 11 35 ?_
  decide +kernel

theorem step445742 : Forces 13 101 17 [1,7,11,0,6,16,4,9,14,10,2,3] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step435757 : Forces 13 101 16 [1,7,11,0,6,0,4,9,14,10,2,3] [] Required := by
  refine splitGap ?_ step445740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445741⟩, True.intro⟩, step445742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411983 : Forces 13 101 15 [1,7,11,0,6,0,4,9,14,10,2,3] [] Required := by
  refine advance 9 12 ?_ step435757
  decide +kernel

theorem step364719 : Forces 13 101 14 [1,7,11,0,6,0,4,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step411980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411981⟩, True.intro⟩, step411982⟩, True.intro⟩, True.intro⟩, step411983⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281779 : Forces 13 101 13 [1,7,11,0,6,0,4,9,0,10,2,3] [] Required := by
  refine advance 6 8 ?_ step364719
  decide +kernel

theorem step193337 : Forces 13 101 12 [1,7,11,0,6,0,4,9,0,10,2,3] [] Required := by
  refine advance 9 11 ?_ step281779
  decide +kernel

theorem step193338 : Forces 13 101 12 [1,7,0,11,6,0,4,9,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x12948631818c6)] ?_
  decide +kernel

theorem step193339 : Forces 13 101 12 [1,7,0,0,6,11,4,9,0,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step193340 : Forces 13 101 12 [1,7,0,0,6,0,4,9,11,10,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step121264 : Forces 13 101 11 [1,7,0,0,6,0,4,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step193336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193337⟩, step193338⟩, True.intro⟩, step193339⟩, True.intro⟩, True.intro⟩, step193340⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66083 : Forces 13 101 10 [1,7,0,0,6,0,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step121259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121260⟩, step121261⟩, True.intro⟩, step121262⟩, True.intro⟩, True.intro⟩, step121263⟩, step121264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121265 : Forces 13 101 11 [1,7,0,0,6,0,4,0,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step193341 : Forces 13 101 12 [1,7,10,0,6,0,4,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step193342 : Forces 13 101 12 [1,7,10,11,6,0,4,0,9,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step193343 : Forces 13 101 12 [1,7,10,0,6,11,4,0,9,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step281780 : Forces 13 101 13 [1,7,10,0,6,0,4,11,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step281781 : Forces 13 101 13 [1,7,10,12,6,0,4,11,9,0,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step281782 : Forces 13 101 13 [1,7,10,0,6,12,4,11,9,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step281783 : Forces 13 101 13 [1,7,10,0,6,0,4,11,9,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step193344 : Forces 13 101 12 [1,7,10,0,6,0,4,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step281780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step281781⟩, True.intro⟩, step281782⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193345 : Forces 13 101 12 [1,7,10,0,6,0,4,0,9,11,2,3] [] Required := by
  refine priced 3 [(1,p 0x990838f18c5162106)] ?_
  decide +kernel

theorem step121266 : Forces 13 101 11 [1,7,10,0,6,0,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step193341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step193342⟩, True.intro⟩, step193343⟩, True.intro⟩, step193344⟩, True.intro⟩, step193345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193346 : Forces 13 101 12 [1,7,0,10,6,0,4,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step281784 : Forces 13 101 13 [1,7,11,10,6,0,4,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step281785 : Forces 13 101 13 [1,7,11,10,6,12,4,0,9,0,2,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step281786 : Forces 13 101 13 [1,7,11,10,6,0,4,12,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step281787 : Forces 13 101 13 [1,7,11,10,6,0,4,0,9,12,2,3] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step193347 : Forces 13 101 12 [1,7,11,10,6,0,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step281784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281785⟩, True.intro⟩, step281786⟩, True.intro⟩, step281787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281788 : Forces 13 101 13 [1,7,0,10,6,11,4,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step281789 : Forces 13 101 13 [1,7,12,10,6,11,4,0,9,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x64c5249928388418420a)] ?_
  decide +kernel

theorem step281790 : Forces 13 101 13 [1,7,0,10,6,11,4,12,9,0,2,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step281791 : Forces 13 101 13 [1,7,0,10,6,11,4,0,9,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step193348 : Forces 13 101 12 [1,7,0,10,6,11,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step281788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281790⟩, True.intro⟩, step281791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281792 : Forces 13 101 13 [1,7,0,10,6,0,4,11,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step281793 : Forces 13 101 13 [1,7,12,10,6,0,4,11,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step281794 : Forces 13 101 13 [1,7,0,10,6,12,4,11,9,0,2,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step281795 : Forces 13 101 13 [1,7,0,10,6,0,4,11,9,12,2,3] [] Required := by
  refine priced 4999 [(345,p 0x4c8314418834518828c2),(172,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step193349 : Forces 13 101 12 [1,7,0,10,6,0,4,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step281792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281793⟩, True.intro⟩, True.intro⟩, step281794⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193350 : Forces 13 101 12 [1,7,0,10,6,0,4,0,9,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step121267 : Forces 13 101 11 [1,7,0,10,6,0,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step193346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193347⟩, True.intro⟩, True.intro⟩, step193348⟩, True.intro⟩, step193349⟩, True.intro⟩, step193350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193351 : Forces 13 101 12 [1,7,0,0,6,10,4,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step281796 : Forces 13 101 13 [1,7,11,0,6,10,4,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step281797 : Forces 13 101 13 [1,7,11,12,6,10,4,0,9,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step281798 : Forces 13 101 13 [1,7,11,0,6,10,4,12,9,0,2,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step281799 : Forces 13 101 13 [1,7,11,0,6,10,4,0,9,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step193352 : Forces 13 101 12 [1,7,11,0,6,10,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step281796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step281797⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281798⟩, True.intro⟩, step281799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281800 : Forces 13 101 13 [1,7,0,11,6,10,4,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step281801 : Forces 13 101 13 [1,7,12,11,6,10,4,0,9,0,2,3] [] Required := by
  refine collision 0 3 4 7 20 ?_
  decide +kernel

theorem step281802 : Forces 13 101 13 [1,7,0,11,6,10,4,12,9,0,2,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step281803 : Forces 13 101 13 [1,7,0,11,6,10,4,0,9,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step193353 : Forces 13 101 12 [1,7,0,11,6,10,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step281800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281802⟩, True.intro⟩, step281803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193354 : Forces 13 101 12 [1,7,0,0,6,10,4,11,9,0,2,3] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step193355 : Forces 13 101 12 [1,7,0,0,6,10,4,0,9,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step121268 : Forces 13 101 11 [1,7,0,0,6,10,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step193351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193352⟩, step193353⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193354⟩, True.intro⟩, step193355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193356 : Forces 13 101 12 [1,7,0,0,6,0,4,10,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step193357 : Forces 13 101 12 [1,7,11,0,6,0,4,10,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step281804 : Forces 13 101 13 [1,7,0,11,6,0,4,10,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step281805 : Forces 13 101 13 [1,7,12,11,6,0,4,10,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step281806 : Forces 13 101 13 [1,7,0,11,6,12,4,10,9,0,2,3] [] Required := by
  refine priced 23 [(1,p 0xc98a48c520628e3c618830c2),(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step281807 : Forces 13 101 13 [1,7,0,11,6,0,4,10,9,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step193358 : Forces 13 101 12 [1,7,0,11,6,0,4,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step281804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281805⟩, True.intro⟩, True.intro⟩, step281806⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281808 : Forces 13 101 13 [1,7,0,0,6,11,4,10,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step281809 : Forces 13 101 13 [1,7,12,0,6,11,4,10,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step281810 : Forces 13 101 13 [1,7,0,12,6,11,4,10,9,0,2,3] [] Required := by
  refine priced 23 [(1,p 0xc98a48c520628e3c618830c2),(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step281811 : Forces 13 101 13 [1,7,0,0,6,11,4,10,9,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step193359 : Forces 13 101 12 [1,7,0,0,6,11,4,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step281808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281809⟩, step281810⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193360 : Forces 13 101 12 [1,7,0,0,6,0,4,10,9,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step121269 : Forces 13 101 11 [1,7,0,0,6,0,4,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step193356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193357⟩, step193358⟩, True.intro⟩, step193359⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121270 : Forces 13 101 11 [1,7,0,0,6,0,4,0,9,10,2,3] [] Required := by
  refine priced 4 [(1,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step66084 : Forces 13 101 10 [1,7,0,0,6,0,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step121265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121266⟩, step121267⟩, True.intro⟩, step121268⟩, True.intro⟩, step121269⟩, True.intro⟩, step121270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121271 : Forces 13 101 11 [1,7,0,0,6,0,4,0,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step281812 : Forces 13 101 13 [1,7,10,0,6,0,4,0,0,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step281813 : Forces 13 101 13 [1,7,10,12,6,0,4,0,0,9,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step281814 : Forces 13 101 13 [1,7,10,0,6,12,4,0,0,9,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step281815 : Forces 13 101 13 [1,7,10,0,6,0,4,12,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step281816 : Forces 13 101 13 [1,7,10,0,6,0,4,0,12,9,2,3] [] Required := by
  refine priced 3 [(1,p 0x990838f18c5162106)] ?_
  decide +kernel

theorem step193361 : Forces 13 101 12 [1,7,10,0,6,0,4,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step281812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step281813⟩, True.intro⟩, step281814⟩, True.intro⟩, step281815⟩, step281816⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121272 : Forces 13 101 11 [1,7,10,0,6,0,4,0,0,9,2,3] [] Required := by
  refine advance 9 11 ?_ step193361
  decide +kernel

theorem step281817 : Forces 13 101 13 [1,7,0,10,6,0,4,0,0,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step364720 : Forces 13 101 14 [1,7,12,10,6,0,4,0,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c83143988),(1,p 0xca64a0e4473143188),(1,p 0x4d321071e318a)] ?_
  decide +kernel

theorem step364721 : Forces 13 101 14 [1,7,12,10,6,13,4,0,0,9,2,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step435758 : Forces 13 101 16 [1,7,12,10,6,0,4,13,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step435759 : Forces 13 101 16 [1,7,12,10,6,15,4,13,0,9,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step435760 : Forces 13 101 16 [1,7,12,10,6,0,4,13,15,9,2,3] [] Required := by
  refine collision 1 4 8 12 29 ?_
  decide +kernel

theorem step411984 : Forces 13 101 15 [1,7,12,10,6,0,4,13,0,9,2,3] [] Required := by
  refine splitGap ?_ step435758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435759⟩, True.intro⟩, True.intro⟩, step435760⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364722 : Forces 13 101 14 [1,7,12,10,6,0,4,13,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step411984
  decide +kernel

theorem step364723 : Forces 13 101 14 [1,7,12,10,6,0,4,0,13,9,2,3] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step281818 : Forces 13 101 13 [1,7,12,10,6,0,4,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step364720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364721⟩, True.intro⟩, step364722⟩, step364723⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281819 : Forces 13 101 13 [1,7,0,10,6,12,4,0,0,9,2,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step281820 : Forces 13 101 13 [1,7,0,10,6,0,4,12,0,9,2,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step364724 : Forces 13 101 14 [1,7,0,10,6,0,4,0,12,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step364725 : Forces 13 101 14 [1,7,13,10,6,0,4,0,12,9,2,3] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step364726 : Forces 13 101 14 [1,7,0,10,6,13,4,0,12,9,2,3] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step435761 : Forces 13 101 16 [1,7,0,10,6,0,4,13,12,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step435762 : Forces 13 101 16 [1,7,15,10,6,0,4,13,12,9,2,3] [] Required := by
  refine collision 0 3 8 11 23 ?_
  decide +kernel

theorem step435763 : Forces 13 101 16 [1,7,0,10,6,15,4,13,12,9,2,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step411985 : Forces 13 101 15 [1,7,0,10,6,0,4,13,12,9,2,3] [] Required := by
  refine splitGap ?_ step435761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435762⟩, True.intro⟩, True.intro⟩, step435763⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364727 : Forces 13 101 14 [1,7,0,10,6,0,4,13,12,9,2,3] [] Required := by
  refine advance 9 12 ?_ step411985
  decide +kernel

theorem step281821 : Forces 13 101 13 [1,7,0,10,6,0,4,0,12,9,2,3] [] Required := by
  refine splitGap ?_ step364724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364725⟩, True.intro⟩, True.intro⟩, step364726⟩, True.intro⟩, step364727⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193362 : Forces 13 101 12 [1,7,0,10,6,0,4,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step281817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281818⟩, True.intro⟩, True.intro⟩, step281819⟩, True.intro⟩, step281820⟩, step281821⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121273 : Forces 13 101 11 [1,7,0,10,6,0,4,0,0,9,2,3] [] Required := by
  refine advance 9 11 ?_ step193362
  decide +kernel

theorem step121274 : Forces 13 101 11 [1,7,0,0,6,10,4,0,0,9,2,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step121275 : Forces 13 101 11 [1,7,0,0,6,0,4,10,0,9,2,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step121276 : Forces 13 101 11 [1,7,0,0,6,0,4,0,10,9,2,3] [] Required := by
  refine priced 10002 [(417,p 0x64c41c890628f2c518828c2),(1250,p 0x4c841c78e628b24318818c2),(416,p 0x4c841c78e628b1c318818c2),(1250,p 0x2108)] ?_
  decide +kernel

theorem step66085 : Forces 13 101 10 [1,7,0,0,6,0,4,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step121271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121272⟩, step121273⟩, True.intro⟩, step121274⟩, True.intro⟩, step121275⟩, step121276⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31195 : Forces 13 101 9 [1,7,0,0,6,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step66079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66080⟩, step66081⟩, True.intro⟩, step66082⟩, True.intro⟩, step66083⟩, step66084⟩, step66085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14178 : Forces 13 101 8 [1,7,0,0,6,0,4,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step31195
  decide +kernel

end Pure13L101
