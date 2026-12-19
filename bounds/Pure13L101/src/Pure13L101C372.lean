import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step27163 : Forces 13 101 9 [1,4,0,0,6,0,2,7,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step27164 : Forces 13 101 9 [1,4,8,0,6,0,2,7,0,0,0,3] [] Required := by
  refine priced 10000 [(789,p 0x65964a4a0524e44831458a41852082902),(527,p 0x6595494a04a4e44731458a41842082102),(526,p 0x32a9294873182108),(526,p 0x195494a4398c),(527,p 0x195494a4318c)] ?_
  decide +kernel

theorem step27165 : Forces 13 101 9 [1,4,0,8,6,0,2,7,0,0,0,3] [] Required := by
  refine priced 10001 [(69,p 0x65964c4a0624e549314498844818840c2),(139,p 0x65964c4a0624e54931449882c518828c2),(834,p 0x65964a4a0524e44831439882c518828c2),(625,p 0x2e5294),(2291,p 0x5ad6)] ?_
  decide +kernel

theorem step27166 : Forces 13 101 9 [1,4,0,0,6,8,2,7,0,0,0,3] [] Required := by
  refine priced 9999 [(86,p 0x65964c4a0624e312618929344818840c2),(29,p 0x65964c4a0624e312612929344818840c2),(86,p 0x65964c4a0624e312612928f3c718838c2),(891,p 0x19659252812938d24418820c2),(431,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step27167 : Forces 13 101 9 [1,4,0,0,6,0,2,7,8,0,0,3] [] Required := by
  refine priced 10007 [(313,p 0x659314918a40c51ca94628f2c518828c2),(625,p 0x659314916a40a51c992628f2c518828c2),(1562,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step111186 : Forces 13 101 11 [1,4,0,0,6,0,2,7,0,8,0,3] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step111187 : Forces 13 101 11 [1,4,10,0,6,0,2,7,0,8,0,3] [] Required := by
  refine priced 10002 [(435,p 0x3262d464b4a0524e4c831478a41852082902),(435,p 0x3262d464a4a0524e4c831478a41852082902),(434,p 0xc98b51525281293911cc5162106)] ?_
  decide +kernel

theorem step111188 : Forces 13 101 11 [1,4,0,10,6,0,2,7,0,8,0,3] [] Required := by
  refine priced 10003 [(233,p 0x3262d464c4a0624e549314418844718838c2),(697,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step111189 : Forces 13 101 11 [1,4,0,0,6,10,2,7,0,8,0,3] [] Required := by
  refine priced 9998 [(333,p 0x3262d464c4a0624e312618929544718838c2),(1334,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step111190 : Forces 13 101 11 [1,4,0,0,6,0,2,7,10,8,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step178503 : Forces 13 101 12 [1,4,0,0,6,0,2,7,0,8,10,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step266489 : Forces 13 101 13 [1,4,11,0,6,0,2,7,0,8,10,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step266490 : Forces 13 101 13 [1,4,11,12,6,0,2,7,0,8,10,3] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step266491 : Forces 13 101 13 [1,4,11,0,6,12,2,7,0,8,10,3] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step266492 : Forces 13 101 13 [1,4,11,0,6,0,2,7,12,8,10,3] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step178504 : Forces 13 101 12 [1,4,11,0,6,0,2,7,0,8,10,3] [] Required := by
  refine splitGap ?_ step266489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step266490⟩, True.intro⟩, step266491⟩, True.intro⟩, True.intro⟩, step266492⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178505 : Forces 13 101 12 [1,4,0,11,6,0,2,7,0,8,10,3] [] Required := by
  refine priced 10000 [(185,p 0x64c4a05a4e4c831441882c518828c2),(371,p 0x64a4a0524e4c831441882c518828c2),(555,p 0x64a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step178506 : Forces 13 101 12 [1,4,0,0,6,11,2,7,0,8,10,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step178507 : Forces 13 101 12 [1,4,0,0,6,0,2,7,11,8,10,3] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step111191 : Forces 13 101 11 [1,4,0,0,6,0,2,7,0,8,10,3] [] Required := by
  refine splitGap ?_ step178503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178504⟩, step178505⟩, True.intro⟩, step178506⟩, True.intro⟩, True.intro⟩, step178507⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58805 : Forces 13 101 10 [1,4,0,0,6,0,2,7,0,8,0,3] [] Required := by
  refine splitGap ?_ step111186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111187⟩, step111188⟩, True.intro⟩, step111189⟩, True.intro⟩, True.intro⟩, step111190⟩, True.intro⟩, step111191⟩, True.intro⟩
  decide +kernel

theorem step27168 : Forces 13 101 9 [1,4,0,0,6,0,2,7,0,8,0,3] [] Required := by
  refine advance 6 8 ?_ step58805
  decide +kernel

theorem step111192 : Forces 13 101 11 [1,4,0,0,6,0,2,7,0,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step266493 : Forces 13 101 13 [1,4,10,0,6,0,2,7,0,0,8,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step266494 : Forces 13 101 13 [1,4,10,12,6,0,2,7,0,0,8,3] [] Required := by
  refine priced 8 [(1,p 0x1964a4a0524e4483143988)] ?_
  decide +kernel

theorem step266495 : Forces 13 101 13 [1,4,10,0,6,12,2,7,0,0,8,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step356247 : Forces 13 101 14 [1,4,10,0,6,0,2,7,12,0,8,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step356248 : Forces 13 101 14 [1,4,10,13,6,0,2,7,12,0,8,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step356249 : Forces 13 101 14 [1,4,10,0,6,13,2,7,12,0,8,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step356250 : Forces 13 101 14 [1,4,10,0,6,0,2,7,12,13,8,3] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step266496 : Forces 13 101 13 [1,4,10,0,6,0,2,7,12,0,8,3] [] Required := by
  refine splitGap ?_ step356247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356248⟩, True.intro⟩, step356249⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356251 : Forces 13 101 14 [1,4,10,0,6,0,2,7,0,12,8,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step356252 : Forces 13 101 14 [1,4,10,13,6,0,2,7,0,12,8,3] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step356253 : Forces 13 101 14 [1,4,10,0,6,13,2,7,0,12,8,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step356254 : Forces 13 101 14 [1,4,10,0,6,0,2,7,13,12,8,3] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step266497 : Forces 13 101 13 [1,4,10,0,6,0,2,7,0,12,8,3] [] Required := by
  refine splitGap ?_ step356251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356252⟩, True.intro⟩, step356253⟩, True.intro⟩, True.intro⟩, step356254⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178508 : Forces 13 101 12 [1,4,10,0,6,0,2,7,0,0,8,3] [] Required := by
  refine splitGap ?_ step266493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step266494⟩, True.intro⟩, step266495⟩, True.intro⟩, True.intro⟩, step266496⟩, step266497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111193 : Forces 13 101 11 [1,4,10,0,6,0,2,7,0,0,8,3] [] Required := by
  refine advance 10 12 ?_ step178508
  decide +kernel

theorem step111194 : Forces 13 101 11 [1,4,0,10,6,0,2,7,0,0,8,3] [] Required := by
  refine priced 9997 [(357,p 0x1964b4a05a4e4c831441882c518828c2),(357,p 0x1964a4a0524e4c831441882c518828c2),(357,p 0x1964a4a0524e44831439882c518828c2),(358,p 0xa52818c6)] ?_
  decide +kernel

theorem step111195 : Forces 13 101 11 [1,4,0,0,6,10,2,7,0,0,8,3] [] Required := by
  refine priced 10006 [(139,p 0x1964c4a0624e312616929344718838c2),(139,p 0x1964c4a0624e2d2612929344718838c2),(139,p 0x1964c4a0624e2d261292933c618830c2),(1250,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step111196 : Forces 13 101 11 [1,4,0,0,6,0,2,7,10,0,8,3] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c992629134518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step266498 : Forces 13 101 13 [1,4,0,0,6,0,2,7,0,10,8,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step356255 : Forces 13 101 14 [1,4,12,0,6,0,2,7,0,10,8,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step407493 : Forces 13 101 15 [1,4,12,13,6,0,2,7,0,10,8,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step407494 : Forces 13 101 15 [1,4,12,13,6,14,2,7,0,10,8,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step407495 : Forces 13 101 15 [1,4,12,13,6,0,2,7,14,10,8,3] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step356256 : Forces 13 101 14 [1,4,12,13,6,0,2,7,0,10,8,3] [] Required := by
  refine splitGap ?_ step407493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407494⟩, True.intro⟩, True.intro⟩, step407495⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356257 : Forces 13 101 14 [1,4,12,0,6,13,2,7,0,10,8,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step356258 : Forces 13 101 14 [1,4,12,0,6,0,2,7,13,10,8,3] [] Required := by
  refine priced 9996 [(76,p 0x54a31499041882084102),(687,p 0x4c931478a41852082902),(153,p 0x4c831478a41852082902)] ?_
  decide +kernel

theorem step266499 : Forces 13 101 13 [1,4,12,0,6,0,2,7,0,10,8,3] [] Required := by
  refine splitGap ?_ step356255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356256⟩, True.intro⟩, step356257⟩, True.intro⟩, True.intro⟩, step356258⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266500 : Forces 13 101 13 [1,4,0,12,6,0,2,7,0,10,8,3] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step266501 : Forces 13 101 13 [1,4,0,0,6,12,2,7,0,10,8,3] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step266502 : Forces 13 101 13 [1,4,0,0,6,0,2,7,12,10,8,3] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step178509 : Forces 13 101 12 [1,4,0,0,6,0,2,7,0,10,8,3] [] Required := by
  refine splitGap ?_ step266498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266499⟩, step266500⟩, True.intro⟩, step266501⟩, True.intro⟩, True.intro⟩, step266502⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111197 : Forces 13 101 11 [1,4,0,0,6,0,2,7,0,10,8,3] [] Required := by
  refine advance 10 12 ?_ step178509
  decide +kernel

theorem step58806 : Forces 13 101 10 [1,4,0,0,6,0,2,7,0,0,8,3] [] Required := by
  refine splitGap ?_ step111192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111193⟩, step111194⟩, True.intro⟩, step111195⟩, True.intro⟩, True.intro⟩, step111196⟩, step111197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27169 : Forces 13 101 9 [1,4,0,0,6,0,2,7,0,0,8,3] [] Required := by
  refine advance 6 8 ?_ step58806
  decide +kernel

theorem step12411 : Forces 13 101 8 [1,4,0,0,6,0,2,7,0,0,0,3] [] Required := by
  refine splitGap ?_ step27163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27164⟩, step27165⟩, True.intro⟩, step27166⟩, True.intro⟩, True.intro⟩, step27167⟩, step27168⟩, step27169⟩, True.intro⟩
  decide +kernel

theorem step27170 : Forces 13 101 9 [1,4,0,0,6,0,2,0,7,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step58807 : Forces 13 101 10 [1,4,8,0,6,0,2,0,7,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step58808 : Forces 13 101 10 [1,4,8,9,6,0,2,0,7,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step58809 : Forces 13 101 10 [1,4,8,0,6,9,2,0,7,0,0,3] [] Required := by
  refine priced 9998 [(588,p 0x32c98a495290712830941478e41872083902),(588,p 0xcaa529244841c2108),(1471,p 0x655294922420e),(588,p 0xcaa5292)] ?_
  decide +kernel

theorem step58810 : Forces 13 101 10 [1,4,8,0,6,0,2,9,7,0,0,3] [] Required := by
  refine priced 10003 [(351,p 0x32c98a48c520628e4c931478a41852082902),(351,p 0x32c98a48a520528e4c931478a41852082902),(351,p 0x32c98a48a520528e4c831458a41852082902),(175,p 0x3252943c63142108)] ?_
  decide +kernel

theorem step111198 : Forces 13 101 11 [1,4,8,0,6,0,2,0,7,9,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step111199 : Forces 13 101 11 [1,4,8,10,6,0,2,0,7,9,0,3] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step111200 : Forces 13 101 11 [1,4,8,0,6,10,2,0,7,9,0,3] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step111201 : Forces 13 101 11 [1,4,8,0,6,0,2,10,7,9,0,3] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step111202 : Forces 13 101 11 [1,4,8,0,6,0,2,0,7,9,10,3] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step58811 : Forces 13 101 10 [1,4,8,0,6,0,2,0,7,9,0,3] [] Required := by
  refine splitGap ?_ step111198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111199⟩, True.intro⟩, step111200⟩, True.intro⟩, step111201⟩, True.intro⟩, True.intro⟩, step111202⟩, True.intro⟩
  decide +kernel

theorem step58812 : Forces 13 101 10 [1,4,8,0,6,0,2,0,7,0,9,3] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step27171 : Forces 13 101 9 [1,4,8,0,6,0,2,0,7,0,0,3] [] Required := by
  refine splitGap ?_ step58807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step58808⟩, True.intro⟩, step58809⟩, True.intro⟩, step58810⟩, True.intro⟩, step58811⟩, step58812⟩, True.intro⟩
  decide +kernel

theorem step27172 : Forces 13 101 9 [1,4,0,8,6,0,2,0,7,0,0,3] [] Required := by
  refine priced 9 [(1,p 0x65931492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step27173 : Forces 13 101 9 [1,4,0,0,6,8,2,0,7,0,0,3] [] Required := by
  refine priced 10000 [(333,p 0x659314932620e29061482913c718838c2),(167,p 0x659314932620e29061282913c718838c2),(667,p 0x1964a524890838b1c318818c2),(166,p 0x195ca52489083891c318818c2)] ?_
  decide +kernel

theorem step27174 : Forces 13 101 9 [1,4,0,0,6,0,2,8,7,0,0,3] [] Required := by
  refine priced 10007 [(313,p 0x659314918a40c51ca94628f2c518828c2),(625,p 0x659314916a40a51c992628f2c518828c2),(1562,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step58813 : Forces 13 101 10 [1,4,0,0,6,0,2,0,7,8,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step111203 : Forces 13 101 11 [1,4,9,0,6,0,2,0,7,8,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step111204 : Forces 13 101 11 [1,4,9,10,6,0,2,0,7,8,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step111205 : Forces 13 101 11 [1,4,9,0,6,10,2,0,7,8,0,3] [] Required := by
  refine priced 9999 [(526,p 0x19316a18b495290712830841478c41852082902),(1579,p 0x325ad444841c2908),(1053,p 0x62d644841c2108)] ?_
  decide +kernel

theorem step111206 : Forces 13 101 11 [1,4,9,0,6,0,2,10,7,8,0,3] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step111207 : Forces 13 101 11 [1,4,9,0,6,0,2,0,7,8,10,3] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step58814 : Forces 13 101 10 [1,4,9,0,6,0,2,0,7,8,0,3] [] Required := by
  refine splitGap ?_ step111203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111204⟩, True.intro⟩, step111205⟩, True.intro⟩, step111206⟩, True.intro⟩, True.intro⟩, step111207⟩, True.intro⟩
  decide +kernel

theorem step58815 : Forces 13 101 10 [1,4,0,9,6,0,2,0,7,8,0,3] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step58816 : Forces 13 101 10 [1,4,0,0,6,9,2,0,7,8,0,3] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step58817 : Forces 13 101 10 [1,4,0,0,6,0,2,9,7,8,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step111208 : Forces 13 101 11 [1,4,0,0,6,0,2,0,7,8,9,3] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step111209 : Forces 13 101 11 [1,4,10,0,6,0,2,0,7,8,9,3] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step111210 : Forces 13 101 11 [1,4,0,10,6,0,2,0,7,8,9,3] [] Required := by
  refine priced 9 [(1,p 0x2a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step111211 : Forces 13 101 11 [1,4,0,0,6,10,2,0,7,8,9,3] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step111212 : Forces 13 101 11 [1,4,0,0,6,0,2,10,7,8,9,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step58818 : Forces 13 101 10 [1,4,0,0,6,0,2,0,7,8,9,3] [] Required := by
  refine splitGap ?_ step111208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111209⟩, step111210⟩, True.intro⟩, step111211⟩, True.intro⟩, step111212⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27175 : Forces 13 101 9 [1,4,0,0,6,0,2,0,7,8,0,3] [] Required := by
  refine splitGap ?_ step58813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58814⟩, step58815⟩, True.intro⟩, step58816⟩, True.intro⟩, step58817⟩, True.intro⟩, True.intro⟩, step58818⟩, True.intro⟩
  decide +kernel

theorem step58819 : Forces 13 101 10 [1,4,0,0,6,0,2,0,7,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step111213 : Forces 13 101 11 [1,4,9,0,6,0,2,0,7,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step111214 : Forces 13 101 11 [1,4,9,10,6,0,2,0,7,0,8,3] [] Required := by
  refine priced 5 [(1,p 0xc96a493250722398a)] ?_
  decide +kernel

theorem step111215 : Forces 13 101 11 [1,4,9,0,6,10,2,0,7,0,8,3] [] Required := by
  refine priced 2 [(2,p 0x14a5084202108)] ?_
  decide +kernel

theorem step111216 : Forces 13 101 11 [1,4,9,0,6,0,2,10,7,0,8,3] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520628e4c931478a41852082902),(667,p 0xc98a48b520528e4c931478a41852082902)] ?_
  decide +kernel

theorem step111217 : Forces 13 101 11 [1,4,9,0,6,0,2,0,7,10,8,3] [] Required := by
  refine priced 10000 [(833,p 0x264a0e3c731458a41842082102),(1667,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step58820 : Forces 13 101 10 [1,4,9,0,6,0,2,0,7,0,8,3] [] Required := by
  refine splitGap ?_ step111213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111214⟩, True.intro⟩, step111215⟩, True.intro⟩, step111216⟩, True.intro⟩, step111217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58821 : Forces 13 101 10 [1,4,0,9,6,0,2,0,7,0,8,3] [] Required := by
  refine priced 9 [(1,p 0x1931492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step58822 : Forces 13 101 10 [1,4,0,0,6,9,2,0,7,0,8,3] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step58823 : Forces 13 101 10 [1,4,0,0,6,0,2,9,7,0,8,3] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step111218 : Forces 13 101 11 [1,4,0,0,6,0,2,0,7,9,8,3] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step111219 : Forces 13 101 11 [1,4,10,0,6,0,2,0,7,9,8,3] [] Required := by
  refine priced 10000 [(833,p 0x264a0e3c731458a41842082102),(1667,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step111220 : Forces 13 101 11 [1,4,0,10,6,0,2,0,7,9,8,3] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step111221 : Forces 13 101 11 [1,4,0,0,6,10,2,0,7,9,8,3] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step111222 : Forces 13 101 11 [1,4,0,0,6,0,2,10,7,9,8,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step58824 : Forces 13 101 10 [1,4,0,0,6,0,2,0,7,9,8,3] [] Required := by
  refine splitGap ?_ step111218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111219⟩, step111220⟩, True.intro⟩, step111221⟩, True.intro⟩, step111222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27176 : Forces 13 101 9 [1,4,0,0,6,0,2,0,7,0,8,3] [] Required := by
  refine splitGap ?_ step58819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58820⟩, step58821⟩, True.intro⟩, step58822⟩, True.intro⟩, step58823⟩, True.intro⟩, step58824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12412 : Forces 13 101 8 [1,4,0,0,6,0,2,0,7,0,0,3] [] Required := by
  refine splitGap ?_ step27170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27171⟩, step27172⟩, True.intro⟩, step27173⟩, True.intro⟩, step27174⟩, True.intro⟩, step27175⟩, step27176⟩, True.intro⟩
  decide +kernel

theorem step27177 : Forces 13 101 9 [1,4,0,0,6,0,2,0,0,7,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step58825 : Forces 13 101 10 [1,4,8,0,6,0,2,0,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step58826 : Forces 13 101 10 [1,4,8,9,6,0,2,0,0,7,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step58827 : Forces 13 101 10 [1,4,8,0,6,9,2,0,0,7,0,3] [] Required := by
  refine priced 10003 [(667,p 0x3262d4655290712830841478a41852082902),(2000,p 0xc96b51544841c2108)] ?_
  decide +kernel

theorem step111223 : Forces 13 101 11 [1,4,8,0,6,0,2,9,0,7,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step111224 : Forces 13 101 11 [1,4,8,10,6,0,2,9,0,7,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step111225 : Forces 13 101 11 [1,4,8,0,6,10,2,9,0,7,0,3] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step111226 : Forces 13 101 11 [1,4,8,0,6,0,2,9,10,7,0,3] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step111227 : Forces 13 101 11 [1,4,8,0,6,0,2,9,0,7,10,3] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step58828 : Forces 13 101 10 [1,4,8,0,6,0,2,9,0,7,0,3] [] Required := by
  refine splitGap ?_ step111223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111224⟩, True.intro⟩, step111225⟩, True.intro⟩, True.intro⟩, step111226⟩, True.intro⟩, step111227⟩, True.intro⟩
  decide +kernel

theorem step111228 : Forces 13 101 11 [1,4,8,0,6,0,2,0,9,7,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step111229 : Forces 13 101 11 [1,4,8,10,6,0,2,0,9,7,0,3] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step111230 : Forces 13 101 11 [1,4,8,0,6,10,2,0,9,7,0,3] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step111231 : Forces 13 101 11 [1,4,8,0,6,0,2,10,9,7,0,3] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step111232 : Forces 13 101 11 [1,4,8,0,6,0,2,0,9,7,10,3] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step58829 : Forces 13 101 10 [1,4,8,0,6,0,2,0,9,7,0,3] [] Required := by
  refine splitGap ?_ step111228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111229⟩, True.intro⟩, step111230⟩, True.intro⟩, step111231⟩, True.intro⟩, True.intro⟩, step111232⟩, True.intro⟩
  decide +kernel

theorem step58830 : Forces 13 101 10 [1,4,8,0,6,0,2,0,0,7,9,3] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step27178 : Forces 13 101 9 [1,4,8,0,6,0,2,0,0,7,0,3] [] Required := by
  refine splitGap ?_ step58825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step58826⟩, True.intro⟩, step58827⟩, True.intro⟩, step58828⟩, step58829⟩, True.intro⟩, step58830⟩, True.intro⟩
  decide +kernel

theorem step27179 : Forces 13 101 9 [1,4,0,8,6,0,2,0,0,7,0,3] [] Required := by
  refine priced 25 [(1,p 0x64c5a8caa520e4c831439882c518828c2),(1,p 0x64c5a8caa520e44831439882c518828c2),(1,p 0x64c5a8caa520e44831439882c418820c2)] ?_
  decide +kernel

theorem step27180 : Forces 13 101 9 [1,4,0,0,6,8,2,0,0,7,0,3] [] Required := by
  refine priced 9999 [(476,p 0x64c5a8cb2620e2d061482913c718838c2),(238,p 0x19316a2a990838b1c318818c2),(476,p 0x64c5a8a90840b1c318818c2),(239,p 0x64c5a8990840b1c318818c2)] ?_
  decide +kernel

theorem step58831 : Forces 13 101 10 [1,4,0,0,6,0,2,8,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step178510 : Forces 13 101 12 [1,4,9,0,6,0,2,8,0,7,0,3] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step178511 : Forces 13 101 12 [1,4,9,11,6,0,2,8,0,7,0,3] [] Required := by
  refine priced 10 [(1,p 0x19316a324a50252722398a),(1,p 0x19316a2a4a50252722398a)] ?_
  decide +kernel

theorem step178512 : Forces 13 101 12 [1,4,9,0,6,11,2,8,0,7,0,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step178513 : Forces 13 101 12 [1,4,9,0,6,0,2,8,11,7,0,3] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step178514 : Forces 13 101 12 [1,4,9,0,6,0,2,8,0,7,11,3] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step111233 : Forces 13 101 11 [1,4,9,0,6,0,2,8,0,7,0,3] [] Required := by
  refine splitGap ?_ step178510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178511⟩, True.intro⟩, step178512⟩, True.intro⟩, True.intro⟩, step178513⟩, True.intro⟩, step178514⟩, True.intro⟩
  decide +kernel

theorem step58832 : Forces 13 101 10 [1,4,9,0,6,0,2,8,0,7,0,3] [] Required := by
  refine advance 6 8 ?_ step111233
  decide +kernel

theorem step58833 : Forces 13 101 10 [1,4,0,9,6,0,2,8,0,7,0,3] [] Required := by
  refine priced 5001 [(26,p 0x3262d464c4a0624e64b31451883c718838c2),(39,p 0x3262d464c4a0624e5ca314498834518828c2),(469,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step58834 : Forces 13 101 10 [1,4,0,0,6,9,2,8,0,7,0,3] [] Required := by
  refine priced 10002 [(200,p 0x3262d464c4a0624e31261492913c718838c2),(333,p 0x19316a325250292712930f24418820c2),(234,p 0x64c5a8a92940d24418820c2),(900,p 0x64c5a8a92940924318818c2),(1066,p 0xb5ac2108)] ?_
  decide +kernel

theorem step58835 : Forces 13 101 10 [1,4,0,0,6,0,2,8,9,7,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step178515 : Forces 13 101 12 [1,4,0,0,6,0,2,8,0,7,9,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step178516 : Forces 13 101 12 [1,4,11,0,6,0,2,8,0,7,9,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step178517 : Forces 13 101 12 [1,4,0,11,6,0,2,8,0,7,9,3] [] Required := by
  refine priced 10000 [(185,p 0x64c4a05a4e4c831441882c518828c2),(371,p 0x64a4a0524e4c831441882c518828c2),(555,p 0x64a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step178518 : Forces 13 101 12 [1,4,0,0,6,11,2,8,0,7,9,3] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step178519 : Forces 13 101 12 [1,4,0,0,6,0,2,8,11,7,9,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step111234 : Forces 13 101 11 [1,4,0,0,6,0,2,8,0,7,9,3] [] Required := by
  refine splitGap ?_ step178515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178516⟩, step178517⟩, True.intro⟩, step178518⟩, True.intro⟩, True.intro⟩, step178519⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58836 : Forces 13 101 10 [1,4,0,0,6,0,2,8,0,7,9,3] [] Required := by
  refine advance 6 8 ?_ step111234
  decide +kernel

theorem step27181 : Forces 13 101 9 [1,4,0,0,6,0,2,8,0,7,0,3] [] Required := by
  refine splitGap ?_ step58831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58832⟩, step58833⟩, True.intro⟩, step58834⟩, True.intro⟩, True.intro⟩, step58835⟩, True.intro⟩, step58836⟩, True.intro⟩
  decide +kernel

theorem step58837 : Forces 13 101 10 [1,4,0,0,6,0,2,0,8,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step111235 : Forces 13 101 11 [1,4,9,0,6,0,2,0,8,7,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step111236 : Forces 13 101 11 [1,4,9,10,6,0,2,0,8,7,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step111237 : Forces 13 101 11 [1,4,9,0,6,10,2,0,8,7,0,3] [] Required := by
  refine priced 9999 [(526,p 0x19316a18b495290712830841478c41852082902),(1579,p 0x325ad444841c2908),(1053,p 0x62d644841c2108)] ?_
  decide +kernel

theorem step111238 : Forces 13 101 11 [1,4,9,0,6,0,2,10,8,7,0,3] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step111239 : Forces 13 101 11 [1,4,9,0,6,0,2,0,8,7,10,3] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step58838 : Forces 13 101 10 [1,4,9,0,6,0,2,0,8,7,0,3] [] Required := by
  refine splitGap ?_ step111235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111236⟩, True.intro⟩, step111237⟩, True.intro⟩, step111238⟩, True.intro⟩, True.intro⟩, step111239⟩, True.intro⟩
  decide +kernel

theorem step58839 : Forces 13 101 10 [1,4,0,9,6,0,2,0,8,7,0,3] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step58840 : Forces 13 101 10 [1,4,0,0,6,9,2,0,8,7,0,3] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step58841 : Forces 13 101 10 [1,4,0,0,6,0,2,9,8,7,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step111240 : Forces 13 101 11 [1,4,0,0,6,0,2,0,8,7,9,3] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step111241 : Forces 13 101 11 [1,4,10,0,6,0,2,0,8,7,9,3] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step111242 : Forces 13 101 11 [1,4,0,10,6,0,2,0,8,7,9,3] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step111243 : Forces 13 101 11 [1,4,0,0,6,10,2,0,8,7,9,3] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step111244 : Forces 13 101 11 [1,4,0,0,6,0,2,10,8,7,9,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step58842 : Forces 13 101 10 [1,4,0,0,6,0,2,0,8,7,9,3] [] Required := by
  refine splitGap ?_ step111240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111241⟩, step111242⟩, True.intro⟩, step111243⟩, True.intro⟩, step111244⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27182 : Forces 13 101 9 [1,4,0,0,6,0,2,0,8,7,0,3] [] Required := by
  refine splitGap ?_ step58837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58838⟩, step58839⟩, True.intro⟩, step58840⟩, True.intro⟩, step58841⟩, True.intro⟩, True.intro⟩, step58842⟩, True.intro⟩
  decide +kernel

theorem step58843 : Forces 13 101 10 [1,4,0,0,6,0,2,0,0,7,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step111245 : Forces 13 101 11 [1,4,9,0,6,0,2,0,0,7,8,3] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step111246 : Forces 13 101 11 [1,4,9,10,6,0,2,0,0,7,8,3] [] Required := by
  refine priced 10002 [(1429,p 0x653250722398a),(1428,p 0x1344841c398c)] ?_
  decide +kernel

theorem step111247 : Forces 13 101 11 [1,4,9,0,6,10,2,0,0,7,8,3] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step111248 : Forces 13 101 11 [1,4,9,0,6,0,2,10,0,7,8,3] [] Required := by
  refine priced 9998 [(526,p 0x64c4a0624e4c831478a41852082902),(2106,p 0x1294873182108),(1052,p 0x1294863182108),(1579,p 0x2108)] ?_
  decide +kernel

theorem step111249 : Forces 13 101 11 [1,4,9,0,6,0,2,0,10,7,8,3] [] Required := by
  refine priced 10000 [(833,p 0x264a0e3c731458a41842082102),(1667,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step58844 : Forces 13 101 10 [1,4,9,0,6,0,2,0,0,7,8,3] [] Required := by
  refine splitGap ?_ step111245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111246⟩, True.intro⟩, step111247⟩, True.intro⟩, step111248⟩, step111249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58845 : Forces 13 101 10 [1,4,0,9,6,0,2,0,0,7,8,3] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step58846 : Forces 13 101 10 [1,4,0,0,6,9,2,0,0,7,8,3] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step58847 : Forces 13 101 10 [1,4,0,0,6,0,2,9,0,7,8,3] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step111250 : Forces 13 101 11 [1,4,0,0,6,0,2,0,9,7,8,3] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step111251 : Forces 13 101 11 [1,4,10,0,6,0,2,0,9,7,8,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step111252 : Forces 13 101 11 [1,4,0,10,6,0,2,0,9,7,8,3] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step111253 : Forces 13 101 11 [1,4,0,0,6,10,2,0,9,7,8,3] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step111254 : Forces 13 101 11 [1,4,0,0,6,0,2,10,9,7,8,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step58848 : Forces 13 101 10 [1,4,0,0,6,0,2,0,9,7,8,3] [] Required := by
  refine splitGap ?_ step111250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111251⟩, step111252⟩, True.intro⟩, step111253⟩, True.intro⟩, step111254⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27183 : Forces 13 101 9 [1,4,0,0,6,0,2,0,0,7,8,3] [] Required := by
  refine splitGap ?_ step58843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58844⟩, step58845⟩, True.intro⟩, step58846⟩, True.intro⟩, step58847⟩, step58848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12413 : Forces 13 101 8 [1,4,0,0,6,0,2,0,0,7,0,3] [] Required := by
  refine splitGap ?_ step27177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27178⟩, step27179⟩, True.intro⟩, step27180⟩, True.intro⟩, step27181⟩, step27182⟩, True.intro⟩, step27183⟩, True.intro⟩
  decide +kernel

end Pure13L101
