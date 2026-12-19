import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step82430 : Forces 13 101 10 [1,5,0,0,8,0,4,3,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step143224 : Forces 13 101 11 [1,5,9,0,8,0,4,3,0,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e4c831478a41852082902),(1,p 0x6596494a04a4e44731468841842082102),(1,p 0x32ca64a503c63142908)] ?_
  decide +kernel

theorem step143225 : Forces 13 101 11 [1,5,9,10,8,0,4,3,0,0,0,2] [] Required := by
  refine priced 10002 [(556,p 0xcb2c98940b49c99062883103186),(555,p 0x65954a4a0524e4483143188),(556,p 0x2e5294)] ?_
  decide +kernel

theorem step143226 : Forces 13 101 11 [1,5,9,0,8,10,4,3,0,0,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step143227 : Forces 13 101 11 [1,5,9,0,8,0,4,3,10,0,0,2] [] Required := by
  refine priced 10001 [(208,p 0x32c98a48c520628e64c31499041882084102),(313,p 0x32c98a48c520628e54a31488c41852082902),(1875,p 0x64a5282108)] ?_
  decide +kernel

theorem step143228 : Forces 13 101 11 [1,5,9,0,8,0,4,3,0,10,0,2] [] Required := by
  refine priced 10002 [(833,p 0x3262d45ca4a0524e44831458a41842082102),(834,p 0x3262d454a4a04a4e44831458a41842082102)] ?_
  decide +kernel

theorem step221186 : Forces 13 101 12 [1,5,9,0,8,0,4,3,0,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step221187 : Forces 13 101 12 [1,5,9,11,8,0,4,3,0,0,10,2] [] Required := by
  refine priced 9998 [(385,p 0x195ca4a0524e4483143988),(769,p 0xcae5250292722418a),(384,p 0xcaa5250252722418a)] ?_
  decide +kernel

theorem step221188 : Forces 13 101 12 [1,5,9,0,8,11,4,3,0,0,10,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step221189 : Forces 13 101 12 [1,5,9,0,8,0,4,3,11,0,10,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step384877 : Forces 13 101 14 [1,5,9,0,8,0,4,3,0,11,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step384878 : Forces 13 101 14 [1,5,9,13,8,0,4,3,0,11,10,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step384879 : Forces 13 101 14 [1,5,9,0,8,13,4,3,0,11,10,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step384880 : Forces 13 101 14 [1,5,9,0,8,0,4,3,13,11,10,2] [] Required := by
  refine priced 11 [(1,p 0x4c931478c41852082902)] ?_
  decide +kernel

theorem step314473 : Forces 13 101 13 [1,5,9,0,8,0,4,3,0,11,10,2] [] Required := by
  refine splitGap ?_ step384877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384878⟩, True.intro⟩, step384879⟩, True.intro⟩, True.intro⟩, step384880⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221190 : Forces 13 101 12 [1,5,9,0,8,0,4,3,0,11,10,2] [] Required := by
  refine advance 10 12 ?_ step314473
  decide +kernel

theorem step143229 : Forces 13 101 11 [1,5,9,0,8,0,4,3,0,0,10,2] [] Required := by
  refine splitGap ?_ step221186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step221187⟩, True.intro⟩, step221188⟩, True.intro⟩, True.intro⟩, step221189⟩, step221190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82431 : Forces 13 101 10 [1,5,9,0,8,0,4,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step143224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143225⟩, True.intro⟩, step143226⟩, True.intro⟩, True.intro⟩, step143227⟩, step143228⟩, step143229⟩, True.intro⟩
  decide +kernel

theorem step82432 : Forces 13 101 10 [1,5,0,9,8,0,4,3,0,0,0,2] [] Required := by
  refine priced 10003 [(526,p 0x65964c4a05a4e4c8314418834518828c2),(527,p 0x6595ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step82433 : Forces 13 101 10 [1,5,0,0,8,9,4,3,0,0,0,2] [] Required := by
  refine priced 5002 [(151,p 0x65964c4a0624e31261492934c818840c2),(43,p 0x65964c4a0624e31261492932c518828c2),(582,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step82434 : Forces 13 101 10 [1,5,0,0,8,0,4,3,9,0,0,2] [] Required := by
  refine priced 9997 [(833,p 0x659314918a40c51c992629134518828c2),(1667,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step143230 : Forces 13 101 11 [1,5,0,0,8,0,4,3,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step143231 : Forces 13 101 11 [1,5,10,0,8,0,4,3,0,9,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d454a4a0524e44831458a41842082102)] ?_
  decide +kernel

theorem step143232 : Forces 13 101 11 [1,5,0,10,8,0,4,3,0,9,0,2] [] Required := by
  refine priced 119 [(1,p 0x3262d464c4a0624e549314418844718838c2),(4,p 0x3262d464c4a05a4e4c8314418834518828c2),(7,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step143233 : Forces 13 101 11 [1,5,0,0,8,10,4,3,0,9,0,2] [] Required := by
  refine priced 9993 [(265,p 0x3262d464c4a0624e312614929344818840c2),(177,p 0x3262d464c4a0624e292612929134518828c2),(1151,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step143234 : Forces 13 101 11 [1,5,0,0,8,0,4,3,10,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step221191 : Forces 13 101 12 [1,5,0,0,8,0,4,3,0,9,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step384881 : Forces 13 101 14 [1,5,11,0,8,0,4,3,0,9,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step384882 : Forces 13 101 14 [1,5,11,13,8,0,4,3,0,9,10,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step384883 : Forces 13 101 14 [1,5,11,0,8,13,4,3,0,9,10,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step384884 : Forces 13 101 14 [1,5,11,0,8,0,4,3,13,9,10,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step314474 : Forces 13 101 13 [1,5,11,0,8,0,4,3,0,9,10,2] [] Required := by
  refine splitGap ?_ step384881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384882⟩, True.intro⟩, step384883⟩, True.intro⟩, True.intro⟩, step384884⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221192 : Forces 13 101 12 [1,5,11,0,8,0,4,3,0,9,10,2] [] Required := by
  refine advance 10 12 ?_ step314474
  decide +kernel

theorem step221193 : Forces 13 101 12 [1,5,0,11,8,0,4,3,0,9,10,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step221194 : Forces 13 101 12 [1,5,0,0,8,11,4,3,0,9,10,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step221195 : Forces 13 101 12 [1,5,0,0,8,0,4,3,11,9,10,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step143235 : Forces 13 101 11 [1,5,0,0,8,0,4,3,0,9,10,2] [] Required := by
  refine splitGap ?_ step221191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221192⟩, step221193⟩, True.intro⟩, step221194⟩, True.intro⟩, True.intro⟩, step221195⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82435 : Forces 13 101 10 [1,5,0,0,8,0,4,3,0,9,0,2] [] Required := by
  refine splitGap ?_ step143230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143231⟩, step143232⟩, True.intro⟩, step143233⟩, True.intro⟩, True.intro⟩, step143234⟩, True.intro⟩, step143235⟩, True.intro⟩
  decide +kernel

theorem step143236 : Forces 13 101 11 [1,5,0,0,8,0,4,3,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step314475 : Forces 13 101 13 [1,5,10,0,8,0,4,3,0,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step384885 : Forces 13 101 14 [1,5,10,12,8,0,4,3,0,0,9,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step384886 : Forces 13 101 14 [1,5,10,12,8,13,4,3,0,0,9,2] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step384887 : Forces 13 101 14 [1,5,10,12,8,0,4,3,13,0,9,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step384888 : Forces 13 101 14 [1,5,10,12,8,0,4,3,0,13,9,2] [] Required := by
  refine collision 2 4 9 11 22 ?_
  decide +kernel

theorem step314476 : Forces 13 101 13 [1,5,10,12,8,0,4,3,0,0,9,2] [] Required := by
  refine splitGap ?_ step384885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384886⟩, True.intro⟩, True.intro⟩, step384887⟩, step384888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314477 : Forces 13 101 13 [1,5,10,0,8,12,4,3,0,0,9,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step314478 : Forces 13 101 13 [1,5,10,0,8,0,4,3,12,0,9,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step384889 : Forces 13 101 14 [1,5,10,0,8,0,4,3,0,12,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step384890 : Forces 13 101 14 [1,5,10,13,8,0,4,3,0,12,9,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step384891 : Forces 13 101 14 [1,5,10,0,8,13,4,3,0,12,9,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step384892 : Forces 13 101 14 [1,5,10,0,8,0,4,3,13,12,9,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step314479 : Forces 13 101 13 [1,5,10,0,8,0,4,3,0,12,9,2] [] Required := by
  refine splitGap ?_ step384889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384890⟩, True.intro⟩, step384891⟩, True.intro⟩, True.intro⟩, step384892⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221196 : Forces 13 101 12 [1,5,10,0,8,0,4,3,0,0,9,2] [] Required := by
  refine splitGap ?_ step314475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step314476⟩, True.intro⟩, step314477⟩, True.intro⟩, True.intro⟩, step314478⟩, step314479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143237 : Forces 13 101 11 [1,5,10,0,8,0,4,3,0,0,9,2] [] Required := by
  refine advance 10 12 ?_ step221196
  decide +kernel

theorem step314480 : Forces 13 101 13 [1,5,0,10,8,0,4,3,0,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step314481 : Forces 13 101 13 [1,5,12,10,8,0,4,3,0,0,9,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step314482 : Forces 13 101 13 [1,5,0,10,8,12,4,3,0,0,9,2] [] Required := by
  refine priced 49 [(4,p 0x32c98940a49c4a4c34518828c2),(1,p 0x1954a4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step314483 : Forces 13 101 13 [1,5,0,10,8,0,4,3,12,0,9,2] [] Required := by
  refine priced 9997 [(294,p 0xc98a48c520628e4c9314418834518828c2),(294,p 0xc98a48c520628e4c931441882c518828c2),(294,p 0xc98a48c520528e4c931441882c518828c2),(1765,p 0x18c6)] ?_
  decide +kernel

theorem step384893 : Forces 13 101 14 [1,5,0,10,8,0,4,3,0,12,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step384894 : Forces 13 101 14 [1,5,13,10,8,0,4,3,0,12,9,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step384895 : Forces 13 101 14 [1,5,0,10,8,13,4,3,0,12,9,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step384896 : Forces 13 101 14 [1,5,0,10,8,0,4,3,13,12,9,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step314484 : Forces 13 101 13 [1,5,0,10,8,0,4,3,0,12,9,2] [] Required := by
  refine splitGap ?_ step384893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384894⟩, True.intro⟩, True.intro⟩, step384895⟩, True.intro⟩, True.intro⟩, step384896⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221197 : Forces 13 101 12 [1,5,0,10,8,0,4,3,0,0,9,2] [] Required := by
  refine splitGap ?_ step314480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314481⟩, True.intro⟩, True.intro⟩, step314482⟩, True.intro⟩, True.intro⟩, step314483⟩, step314484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143238 : Forces 13 101 11 [1,5,0,10,8,0,4,3,0,0,9,2] [] Required := by
  refine advance 10 12 ?_ step221197
  decide +kernel

theorem step143239 : Forces 13 101 11 [1,5,0,0,8,10,4,3,0,0,9,2] [] Required := by
  refine priced 9996 [(185,p 0x1964c4a0624e31261892954c818840c2),(185,p 0x1964c4a0624e292614929344618830c2),(1297,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step143240 : Forces 13 101 11 [1,5,0,0,8,0,4,3,10,0,9,2] [] Required := by
  refine priced 50 [(1,p 0x19314918a40a51c992629134518828c2),(4,p 0x19314918a40a51c992628d2c518828c2),(2,p 0x18c61218c6),(2,p 0x18c6)] ?_
  decide +kernel

theorem step314485 : Forces 13 101 13 [1,5,0,0,8,0,4,3,0,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step384897 : Forces 13 101 14 [1,5,12,0,8,0,4,3,0,10,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step384898 : Forces 13 101 14 [1,5,12,13,8,0,4,3,0,10,9,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step384899 : Forces 13 101 14 [1,5,12,0,8,13,4,3,0,10,9,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step384900 : Forces 13 101 14 [1,5,12,0,8,0,4,3,13,10,9,2] [] Required := by
  refine priced 11 [(1,p 0x4c931478c41852082902)] ?_
  decide +kernel

theorem step314486 : Forces 13 101 13 [1,5,12,0,8,0,4,3,0,10,9,2] [] Required := by
  refine splitGap ?_ step384897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384898⟩, True.intro⟩, step384899⟩, True.intro⟩, True.intro⟩, step384900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384901 : Forces 13 101 14 [1,5,0,12,8,0,4,3,0,10,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step384902 : Forces 13 101 14 [1,5,13,12,8,0,4,3,0,10,9,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step384903 : Forces 13 101 14 [1,5,0,12,8,13,4,3,0,10,9,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step384904 : Forces 13 101 14 [1,5,0,12,8,0,4,3,13,10,9,2] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step314487 : Forces 13 101 13 [1,5,0,12,8,0,4,3,0,10,9,2] [] Required := by
  refine splitGap ?_ step384901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384902⟩, True.intro⟩, True.intro⟩, step384903⟩, True.intro⟩, True.intro⟩, step384904⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314488 : Forces 13 101 13 [1,5,0,0,8,12,4,3,0,10,9,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step314489 : Forces 13 101 13 [1,5,0,0,8,0,4,3,12,10,9,2] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step221198 : Forces 13 101 12 [1,5,0,0,8,0,4,3,0,10,9,2] [] Required := by
  refine splitGap ?_ step314485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314486⟩, step314487⟩, True.intro⟩, step314488⟩, True.intro⟩, True.intro⟩, step314489⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143241 : Forces 13 101 11 [1,5,0,0,8,0,4,3,0,10,9,2] [] Required := by
  refine advance 10 12 ?_ step221198
  decide +kernel

theorem step82436 : Forces 13 101 10 [1,5,0,0,8,0,4,3,0,0,9,2] [] Required := by
  refine splitGap ?_ step143236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143237⟩, step143238⟩, True.intro⟩, step143239⟩, True.intro⟩, True.intro⟩, step143240⟩, step143241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39551 : Forces 13 101 9 [1,5,0,0,8,0,4,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step82430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82431⟩, step82432⟩, True.intro⟩, step82433⟩, True.intro⟩, True.intro⟩, step82434⟩, step82435⟩, step82436⟩, True.intro⟩
  decide +kernel

theorem step39552 : Forces 13 101 9 [1,5,0,0,0,8,4,3,0,0,0,2] [] Required := by
  refine priced 9997 [(119,p 0xcb2c98940c49c624c55344818840c2),(238,p 0xcb2b94940a49c4a4c44f24418820c2),(833,p 0xcb2a94940a49c4a4c44b24418820c2),(1429,p 0x64a52859218c6)] ?_
  decide +kernel

theorem step39553 : Forces 13 101 9 [1,5,0,0,0,0,4,3,8,0,0,2] [] Required := by
  refine priced 13 [(1,p 0xcb26292314818a3954d134518828c2)] ?_
  decide +kernel

theorem step82437 : Forces 13 101 10 [1,5,0,0,0,0,4,3,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step82438 : Forces 13 101 10 [1,5,9,0,0,0,4,3,0,8,0,2] [] Required := by
  refine priced 5 [(1,p 0x64c5a8a94940949c89e58841842082102),(1,p 0xb5ac294a)] ?_
  decide +kernel

theorem step143242 : Forces 13 101 11 [1,5,0,9,0,0,4,3,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step143243 : Forces 13 101 11 [1,5,10,9,0,0,4,3,0,8,0,2] [] Required := by
  refine priced 5 [(1,p 0xc98b51529281293913c52902946)] ?_
  decide +kernel

theorem step221199 : Forces 13 101 12 [1,5,0,9,10,0,4,3,0,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step221200 : Forces 13 101 12 [1,5,11,9,10,0,4,3,0,8,0,2] [] Required := by
  refine priced 9998 [(345,p 0x3262d464a4a0524e4483143988),(689,p 0x3262d464a4a0524e4483143188),(345,p 0x3262d454a4a04a4e4483143188)] ?_
  decide +kernel

theorem step221201 : Forces 13 101 12 [1,5,0,9,10,11,4,3,0,8,0,2] [] Required := by
  refine priced 10005 [(455,p 0x64c5a8c98940a49c524c34518828c2),(909,p 0x3262d454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step221202 : Forces 13 101 12 [1,5,0,9,10,0,4,3,11,8,0,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step221203 : Forces 13 101 12 [1,5,0,9,10,0,4,3,0,8,11,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step143244 : Forces 13 101 11 [1,5,0,9,10,0,4,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step221199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221200⟩, True.intro⟩, True.intro⟩, step221201⟩, True.intro⟩, True.intro⟩, step221202⟩, True.intro⟩, step221203⟩, True.intro⟩
  decide +kernel

theorem step143245 : Forces 13 101 11 [1,5,0,9,0,10,4,3,0,8,0,2] [] Required := by
  refine priced 10002 [(833,p 0x3262d454a4a0524e252622314824418820c2),(834,p 0x19316a2a5250252722314824418820c2)] ?_
  decide +kernel

theorem step143246 : Forces 13 101 11 [1,5,0,9,0,0,4,3,10,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step221204 : Forces 13 101 12 [1,5,0,9,0,0,4,3,0,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step221205 : Forces 13 101 12 [1,5,11,9,0,0,4,3,0,8,10,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step221206 : Forces 13 101 12 [1,5,0,9,11,0,4,3,0,8,10,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step221207 : Forces 13 101 12 [1,5,0,9,0,11,4,3,0,8,10,2] [] Required := by
  refine collision 5 8 9 11 18 ?_
  decide +kernel

theorem step221208 : Forces 13 101 12 [1,5,0,9,0,0,4,3,11,8,10,2] [] Required := by
  refine collision 6 9 9 11 18 ?_
  decide +kernel

theorem step143247 : Forces 13 101 11 [1,5,0,9,0,0,4,3,0,8,10,2] [] Required := by
  refine splitGap ?_ step221204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221205⟩, True.intro⟩, step221206⟩, step221207⟩, True.intro⟩, True.intro⟩, step221208⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82439 : Forces 13 101 10 [1,5,0,9,0,0,4,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step143242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143243⟩, True.intro⟩, step143244⟩, step143245⟩, True.intro⟩, True.intro⟩, step143246⟩, True.intro⟩, step143247⟩, True.intro⟩
  decide +kernel

theorem step143248 : Forces 13 101 11 [1,5,0,0,9,0,4,3,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step143249 : Forces 13 101 11 [1,5,10,0,9,0,4,3,0,8,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d454a4a0524e44831458a41842082102)] ?_
  decide +kernel

theorem step221209 : Forces 13 101 12 [1,5,0,10,9,0,4,3,0,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step221210 : Forces 13 101 12 [1,5,11,10,9,0,4,3,0,8,0,2] [] Required := by
  refine priced 9998 [(345,p 0x3262d464a4a0524e4483143988),(689,p 0x3262d464a4a0524e4483143188),(345,p 0x3262d454a4a04a4e4483143188)] ?_
  decide +kernel

theorem step221211 : Forces 13 101 12 [1,5,0,10,9,11,4,3,0,8,0,2] [] Required := by
  refine priced 10005 [(455,p 0x64c5a8c98940a49c524c34518828c2),(909,p 0x3262d454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step221212 : Forces 13 101 12 [1,5,0,10,9,0,4,3,11,8,0,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step221213 : Forces 13 101 12 [1,5,0,10,9,0,4,3,0,8,11,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step143250 : Forces 13 101 11 [1,5,0,10,9,0,4,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step221209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221210⟩, True.intro⟩, True.intro⟩, step221211⟩, True.intro⟩, True.intro⟩, step221212⟩, True.intro⟩, step221213⟩, True.intro⟩
  decide +kernel

theorem step143251 : Forces 13 101 11 [1,5,0,0,9,10,4,3,0,8,0,2] [] Required := by
  refine priced 9993 [(265,p 0x3262d464c4a0624e312614929344818840c2),(177,p 0x3262d464c4a0624e292612929134518828c2),(1151,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step143252 : Forces 13 101 11 [1,5,0,0,9,0,4,3,10,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step221214 : Forces 13 101 12 [1,5,0,0,9,0,4,3,0,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step384905 : Forces 13 101 14 [1,5,11,0,9,0,4,3,0,8,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step422531 : Forces 13 101 15 [1,5,11,13,9,0,4,3,0,8,10,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step422532 : Forces 13 101 15 [1,5,11,13,9,14,4,3,0,8,10,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step422533 : Forces 13 101 15 [1,5,11,13,9,0,4,3,14,8,10,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step384906 : Forces 13 101 14 [1,5,11,13,9,0,4,3,0,8,10,2] [] Required := by
  refine splitGap ?_ step422531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422532⟩, True.intro⟩, True.intro⟩, step422533⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384907 : Forces 13 101 14 [1,5,11,0,9,13,4,3,0,8,10,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step384908 : Forces 13 101 14 [1,5,11,0,9,0,4,3,13,8,10,2] [] Required := by
  refine collision 6 9 9 12 20 ?_
  decide +kernel

theorem step314490 : Forces 13 101 13 [1,5,11,0,9,0,4,3,0,8,10,2] [] Required := by
  refine splitGap ?_ step384905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384906⟩, True.intro⟩, step384907⟩, True.intro⟩, True.intro⟩, step384908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221215 : Forces 13 101 12 [1,5,11,0,9,0,4,3,0,8,10,2] [] Required := by
  refine advance 10 12 ?_ step314490
  decide +kernel

theorem step221216 : Forces 13 101 12 [1,5,0,11,9,0,4,3,0,8,10,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step221217 : Forces 13 101 12 [1,5,0,0,9,11,4,3,0,8,10,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step221218 : Forces 13 101 12 [1,5,0,0,9,0,4,3,11,8,10,2] [] Required := by
  refine collision 6 9 9 11 18 ?_
  decide +kernel

theorem step143253 : Forces 13 101 11 [1,5,0,0,9,0,4,3,0,8,10,2] [] Required := by
  refine splitGap ?_ step221214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221215⟩, step221216⟩, True.intro⟩, step221217⟩, True.intro⟩, True.intro⟩, step221218⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82440 : Forces 13 101 10 [1,5,0,0,9,0,4,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step143248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143249⟩, step143250⟩, True.intro⟩, step143251⟩, True.intro⟩, True.intro⟩, step143252⟩, True.intro⟩, step143253⟩, True.intro⟩
  decide +kernel

theorem step82441 : Forces 13 101 10 [1,5,0,0,0,9,4,3,0,8,0,2] [] Required := by
  refine priced 10003 [(385,p 0x64c5a8c98940c49c524c45134518828c2),(384,p 0x64c5a8a94940a49c4a4c44b24418820c2),(385,p 0x3262d454a4a04a4e44b24418820c2),(1538,p 0xc5ac59218c6)] ?_
  decide +kernel

theorem step82442 : Forces 13 101 10 [1,5,0,0,0,0,4,3,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step143254 : Forces 13 101 11 [1,5,0,0,0,0,4,3,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step314491 : Forces 13 101 13 [1,5,10,0,0,0,4,3,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a278a41852082902),(1,p 0xc92940949c89e68841842082102),(1,p 0x4c94a079a2908)] ?_
  decide +kernel

theorem step314492 : Forces 13 101 13 [1,5,10,12,0,0,4,3,0,8,9,2] [] Required := by
  refine priced 4 [(1,p 0xa92940949c89a2948)] ?_
  decide +kernel

theorem step384909 : Forces 13 101 14 [1,5,10,0,12,0,4,3,0,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step422534 : Forces 13 101 15 [1,5,10,13,12,0,4,3,0,8,9,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step422535 : Forces 13 101 15 [1,5,10,13,12,14,4,3,0,8,9,2] [] Required := by
  refine priced 2 [(1,p 0x264a50)] ?_
  decide +kernel

theorem step422536 : Forces 13 101 15 [1,5,10,13,12,0,4,3,14,8,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step384910 : Forces 13 101 14 [1,5,10,13,12,0,4,3,0,8,9,2] [] Required := by
  refine splitGap ?_ step422534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422535⟩, True.intro⟩, True.intro⟩, step422536⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384911 : Forces 13 101 14 [1,5,10,0,12,13,4,3,0,8,9,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step384912 : Forces 13 101 14 [1,5,10,0,12,0,4,3,13,8,9,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step314493 : Forces 13 101 13 [1,5,10,0,12,0,4,3,0,8,9,2] [] Required := by
  refine splitGap ?_ step384909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384910⟩, True.intro⟩, step384911⟩, True.intro⟩, True.intro⟩, step384912⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314494 : Forces 13 101 13 [1,5,10,0,0,12,4,3,0,8,9,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step314495 : Forces 13 101 13 [1,5,10,0,0,0,4,3,12,8,9,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step221219 : Forces 13 101 12 [1,5,10,0,0,0,4,3,0,8,9,2] [] Required := by
  refine splitGap ?_ step314491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step314492⟩, step314493⟩, step314494⟩, True.intro⟩, True.intro⟩, step314495⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143255 : Forces 13 101 11 [1,5,10,0,0,0,4,3,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step221219
  decide +kernel

theorem step314496 : Forces 13 101 13 [1,5,0,10,0,0,4,3,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step314497 : Forces 13 101 13 [1,5,12,10,0,0,4,3,0,8,9,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step384913 : Forces 13 101 14 [1,5,0,10,12,0,4,3,0,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step384914 : Forces 13 101 14 [1,5,13,10,12,0,4,3,0,8,9,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step384915 : Forces 13 101 14 [1,5,0,10,12,13,4,3,0,8,9,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step384916 : Forces 13 101 14 [1,5,0,10,12,0,4,3,13,8,9,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step314498 : Forces 13 101 13 [1,5,0,10,12,0,4,3,0,8,9,2] [] Required := by
  refine splitGap ?_ step384913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384914⟩, True.intro⟩, True.intro⟩, step384915⟩, True.intro⟩, True.intro⟩, step384916⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314499 : Forces 13 101 13 [1,5,0,10,0,12,4,3,0,8,9,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step314500 : Forces 13 101 13 [1,5,0,10,0,0,4,3,12,8,9,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step221220 : Forces 13 101 12 [1,5,0,10,0,0,4,3,0,8,9,2] [] Required := by
  refine splitGap ?_ step314496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314497⟩, True.intro⟩, step314498⟩, step314499⟩, True.intro⟩, True.intro⟩, step314500⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143256 : Forces 13 101 11 [1,5,0,10,0,0,4,3,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step221220
  decide +kernel

theorem step314501 : Forces 13 101 13 [1,5,0,0,10,0,4,3,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step314502 : Forces 13 101 13 [1,5,12,0,10,0,4,3,0,8,9,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step384917 : Forces 13 101 14 [1,5,0,12,10,0,4,3,0,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step384918 : Forces 13 101 14 [1,5,13,12,10,0,4,3,0,8,9,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step384919 : Forces 13 101 14 [1,5,0,12,10,13,4,3,0,8,9,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step384920 : Forces 13 101 14 [1,5,0,12,10,0,4,3,13,8,9,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step314503 : Forces 13 101 13 [1,5,0,12,10,0,4,3,0,8,9,2] [] Required := by
  refine splitGap ?_ step384917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384918⟩, True.intro⟩, True.intro⟩, step384919⟩, True.intro⟩, True.intro⟩, step384920⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314504 : Forces 13 101 13 [1,5,0,0,10,12,4,3,0,8,9,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step314505 : Forces 13 101 13 [1,5,0,0,10,0,4,3,12,8,9,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step221221 : Forces 13 101 12 [1,5,0,0,10,0,4,3,0,8,9,2] [] Required := by
  refine splitGap ?_ step314501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314502⟩, step314503⟩, True.intro⟩, step314504⟩, True.intro⟩, True.intro⟩, step314505⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143257 : Forces 13 101 11 [1,5,0,0,10,0,4,3,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step221221
  decide +kernel

theorem step143258 : Forces 13 101 11 [1,5,0,0,0,10,4,3,0,8,9,2] [] Required := by
  refine collision 5 8 9 11 17 ?_
  decide +kernel

theorem step143259 : Forces 13 101 11 [1,5,0,0,0,0,4,3,10,8,9,2] [] Required := by
  refine collision 6 9 9 11 17 ?_
  decide +kernel

theorem step82443 : Forces 13 101 10 [1,5,0,0,0,0,4,3,0,8,9,2] [] Required := by
  refine splitGap ?_ step143254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143255⟩, step143256⟩, step143257⟩, step143258⟩, True.intro⟩, True.intro⟩, step143259⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39554 : Forces 13 101 9 [1,5,0,0,0,0,4,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step82437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82438⟩, step82439⟩, step82440⟩, step82441⟩, True.intro⟩, True.intro⟩, step82442⟩, True.intro⟩, step82443⟩, True.intro⟩
  decide +kernel

end Pure13L101
