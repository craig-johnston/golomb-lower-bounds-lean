import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7376 : Forces 13 101 7 [1,0,0,0,3,0,4,5,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19659312812939320c51e5962882),(1,p 0x1965925281293911cc51a4922082),(1,p 0xcb2992940f18c51638e1882)] ?_
  decide +kernel

theorem step35952 : Forces 13 101 9 [1,6,0,0,3,0,4,5,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step136404 : Forces 13 101 11 [1,6,8,0,3,0,4,5,0,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e4c831478a41852082902),(1,p 0x6596494a04a4e44731468841842082102),(1,p 0x32ca64a503c63142908)] ?_
  decide +kernel

theorem step136405 : Forces 13 101 11 [1,6,8,10,3,0,4,5,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e4c83143988),(1,p 0x6596494a04a4e4473143188),(1,p 0x1965325281e318a)] ?_
  decide +kernel

theorem step136406 : Forces 13 101 11 [1,6,8,0,3,10,4,5,0,0,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step136407 : Forces 13 101 11 [1,6,8,0,3,0,4,5,10,0,0,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step213178 : Forces 13 101 12 [1,6,8,0,3,0,4,5,0,10,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step213179 : Forces 13 101 12 [1,6,8,11,3,0,4,5,0,10,0,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step213180 : Forces 13 101 12 [1,6,8,0,3,11,4,5,0,10,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step213181 : Forces 13 101 12 [1,6,8,0,3,0,4,5,11,10,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d24c931468a41852082902)] ?_
  decide +kernel

theorem step305926 : Forces 13 101 13 [1,6,8,0,3,0,4,5,0,10,11,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step305927 : Forces 13 101 13 [1,6,8,12,3,0,4,5,0,10,11,2] [] Required := by
  refine collision 2 5 9 12 23 ?_
  decide +kernel

theorem step305928 : Forces 13 101 13 [1,6,8,0,3,12,4,5,0,10,11,2] [] Required := by
  refine collision 5 8 9 11 21 ?_
  decide +kernel

theorem step305929 : Forces 13 101 13 [1,6,8,0,3,0,4,5,12,10,11,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step213182 : Forces 13 101 12 [1,6,8,0,3,0,4,5,0,10,11,2] [] Required := by
  refine splitGap ?_ step305926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305927⟩, True.intro⟩, step305928⟩, True.intro⟩, True.intro⟩, step305929⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136408 : Forces 13 101 11 [1,6,8,0,3,0,4,5,0,10,0,2] [] Required := by
  refine splitGap ?_ step213178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213179⟩, True.intro⟩, step213180⟩, True.intro⟩, True.intro⟩, step213181⟩, True.intro⟩, step213182⟩, True.intro⟩
  decide +kernel

theorem step213183 : Forces 13 101 12 [1,6,8,0,3,0,4,5,0,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step213184 : Forces 13 101 12 [1,6,8,11,3,0,4,5,0,0,10,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step213185 : Forces 13 101 12 [1,6,8,0,3,11,4,5,0,0,10,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step213186 : Forces 13 101 12 [1,6,8,0,3,0,4,5,11,0,10,2] [] Required := by
  refine priced 5001 [(185,p 0xc98a48c520628e54931488c41852082902),(93,p 0xc98a48c520628e4c931478a41852082902),(185,p 0xc98a48a520528e4c831478a41852082902)] ?_
  decide +kernel

theorem step378747 : Forces 13 101 14 [1,6,8,0,3,0,4,5,0,11,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step378748 : Forces 13 101 14 [1,6,8,13,3,0,4,5,0,11,10,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step378749 : Forces 13 101 14 [1,6,8,0,3,13,4,5,0,11,10,2] [] Required := by
  refine priced 10000 [(3333,p 0x132528162106),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step378750 : Forces 13 101 14 [1,6,8,0,3,0,4,5,13,11,10,2] [] Required := by
  refine priced 10 [(1,p 0x4c931478a41852082902)] ?_
  decide +kernel

theorem step305930 : Forces 13 101 13 [1,6,8,0,3,0,4,5,0,11,10,2] [] Required := by
  refine splitGap ?_ step378747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378748⟩, True.intro⟩, step378749⟩, True.intro⟩, True.intro⟩, step378750⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213187 : Forces 13 101 12 [1,6,8,0,3,0,4,5,0,11,10,2] [] Required := by
  refine advance 10 12 ?_ step305930
  decide +kernel

theorem step136409 : Forces 13 101 11 [1,6,8,0,3,0,4,5,0,0,10,2] [] Required := by
  refine splitGap ?_ step213183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213184⟩, True.intro⟩, step213185⟩, True.intro⟩, True.intro⟩, step213186⟩, step213187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76284 : Forces 13 101 10 [1,6,8,0,3,0,4,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step136404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136405⟩, True.intro⟩, step136406⟩, True.intro⟩, True.intro⟩, step136407⟩, step136408⟩, step136409⟩, True.intro⟩
  decide +kernel

theorem step35953 : Forces 13 101 9 [1,6,8,0,3,0,4,5,0,0,0,2] [] Required := by
  refine advance 6 8 ?_ step76284
  decide +kernel

theorem step35954 : Forces 13 101 9 [1,6,0,8,3,0,4,5,0,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x65964b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step35955 : Forces 13 101 9 [1,6,0,0,3,8,4,5,0,0,0,2] [] Required := by
  refine priced 9999 [(476,p 0x65964c4a0524e29261492913c718838c2),(476,p 0xcb2a92940b1c318818c2),(477,p 0x32c92948b1c318818c2),(952,p 0xcaa4a52)] ?_
  decide +kernel

theorem step35956 : Forces 13 101 9 [1,6,0,0,3,0,4,5,8,0,0,2] [] Required := by
  refine priced 9997 [(476,p 0x659314918a40b51c992628f34518828c2),(476,p 0x659314918a40a51c992628f2c518828c2),(953,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step136410 : Forces 13 101 11 [1,6,0,0,3,0,4,5,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step213188 : Forces 13 101 12 [1,6,10,0,3,0,4,5,0,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step213189 : Forces 13 101 12 [1,6,10,11,3,0,4,5,0,8,0,2] [] Required := by
  refine priced 8 [(1,p 0x3262d464a4a0524e4483143988)] ?_
  decide +kernel

theorem step213190 : Forces 13 101 12 [1,6,10,0,3,11,4,5,0,8,0,2] [] Required := by
  refine priced 10005 [(455,p 0x19316a326250292712930949488e41862083102),(1477,p 0x3262d45494a02908),(113,p 0xc98b5094a42908)] ?_
  decide +kernel

theorem step213191 : Forces 13 101 12 [1,6,10,0,3,0,4,5,11,8,0,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step305931 : Forces 13 101 13 [1,6,10,0,3,0,4,5,0,8,11,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step305932 : Forces 13 101 13 [1,6,10,12,3,0,4,5,0,8,11,2] [] Required := by
  refine priced 10003 [(714,p 0x64a4a04a4e4483143988),(715,p 0x64a4a04a4e4473143188)] ?_
  decide +kernel

theorem step305933 : Forces 13 101 13 [1,6,10,0,3,12,4,5,0,8,11,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step305934 : Forces 13 101 13 [1,6,10,0,3,0,4,5,12,8,11,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step213192 : Forces 13 101 12 [1,6,10,0,3,0,4,5,0,8,11,2] [] Required := by
  refine splitGap ?_ step305931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305932⟩, True.intro⟩, step305933⟩, True.intro⟩, True.intro⟩, step305934⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136411 : Forces 13 101 11 [1,6,10,0,3,0,4,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step213188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213189⟩, True.intro⟩, step213190⟩, True.intro⟩, True.intro⟩, step213191⟩, True.intro⟩, step213192⟩, True.intro⟩
  decide +kernel

theorem step136412 : Forces 13 101 11 [1,6,0,10,3,0,4,5,0,8,0,2] [] Required := by
  refine priced 9998 [(345,p 0x3262d464c4a0624e549314418834518828c2),(689,p 0x3262d45ca4a0524e44831439882c518828c2),(173,p 0xc5ac20c6)] ?_
  decide +kernel

theorem step136413 : Forces 13 101 11 [1,6,0,0,3,10,4,5,0,8,0,2] [] Required := by
  refine priced 9998 [(93,p 0x3262d464c4a0624e312618929544818840c2),(185,p 0x3262d464c4a0624e312618929544718838c2),(92,p 0x3262d464c4a0524e292614929144718838c2),(1297,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step136414 : Forces 13 101 11 [1,6,0,0,3,0,4,5,10,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step213193 : Forces 13 101 12 [1,6,0,0,3,0,4,5,0,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step213194 : Forces 13 101 12 [1,6,11,0,3,0,4,5,0,8,10,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step213195 : Forces 13 101 12 [1,6,0,11,3,0,4,5,0,8,10,2] [] Required := by
  refine priced 10003 [(526,p 0x64c4a0524e4c8314418834518828c2),(527,p 0x64a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step213196 : Forces 13 101 12 [1,6,0,0,3,11,4,5,0,8,10,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step213197 : Forces 13 101 12 [1,6,0,0,3,0,4,5,11,8,10,2] [] Required := by
  refine collision 6 9 9 12 20 ?_
  decide +kernel

theorem step136415 : Forces 13 101 11 [1,6,0,0,3,0,4,5,0,8,10,2] [] Required := by
  refine splitGap ?_ step213193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213194⟩, step213195⟩, True.intro⟩, step213196⟩, True.intro⟩, True.intro⟩, step213197⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76285 : Forces 13 101 10 [1,6,0,0,3,0,4,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step136410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136411⟩, step136412⟩, True.intro⟩, step136413⟩, True.intro⟩, True.intro⟩, step136414⟩, True.intro⟩, step136415⟩, True.intro⟩
  decide +kernel

theorem step35957 : Forces 13 101 9 [1,6,0,0,3,0,4,5,0,8,0,2] [] Required := by
  refine advance 6 8 ?_ step76285
  decide +kernel

theorem step213198 : Forces 13 101 12 [1,6,0,0,3,0,4,5,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step305935 : Forces 13 101 13 [1,6,11,0,3,0,4,5,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step305936 : Forces 13 101 13 [1,6,11,12,3,0,4,5,0,0,8,2] [] Required := by
  refine priced 8 [(1,p 0x1964a4a0524e4483143988)] ?_
  decide +kernel

theorem step305937 : Forces 13 101 13 [1,6,11,0,3,12,4,5,0,0,8,2] [] Required := by
  refine priced 10000 [(1667,p 0xca64a502527162906),(1666,p 0x194c94a02908),(1667,p 0x4a52)] ?_
  decide +kernel

theorem step305938 : Forces 13 101 13 [1,6,11,0,3,0,4,5,12,0,8,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step378751 : Forces 13 101 14 [1,6,11,0,3,0,4,5,0,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step419304 : Forces 13 101 15 [1,6,11,13,3,0,4,5,0,12,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step419305 : Forces 13 101 15 [1,6,11,13,3,14,4,5,0,12,8,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step419306 : Forces 13 101 15 [1,6,11,13,3,0,4,5,14,12,8,2] [] Required := by
  refine collision 0 5 8 11 34 ?_
  decide +kernel

theorem step378752 : Forces 13 101 14 [1,6,11,13,3,0,4,5,0,12,8,2] [] Required := by
  refine splitGap ?_ step419304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419305⟩, True.intro⟩, True.intro⟩, step419306⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378753 : Forces 13 101 14 [1,6,11,0,3,13,4,5,0,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step378754 : Forces 13 101 14 [1,6,11,0,3,0,4,5,13,12,8,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step305939 : Forces 13 101 13 [1,6,11,0,3,0,4,5,0,12,8,2] [] Required := by
  refine splitGap ?_ step378751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378752⟩, True.intro⟩, step378753⟩, True.intro⟩, True.intro⟩, step378754⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213199 : Forces 13 101 12 [1,6,11,0,3,0,4,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step305935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305936⟩, True.intro⟩, step305937⟩, True.intro⟩, True.intro⟩, step305938⟩, step305939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213200 : Forces 13 101 12 [1,6,0,11,3,0,4,5,0,0,8,2] [] Required := by
  refine priced 10003 [(526,p 0x1964c4a0524e4c8314418834518828c2),(527,p 0x1964a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step213201 : Forces 13 101 12 [1,6,0,0,3,11,4,5,0,0,8,2] [] Required := by
  refine priced 4999 [(185,p 0x1964c4a0524e29261292913c618830c2),(741,p 0x32a92940d1c318818c2)] ?_
  decide +kernel

theorem step213202 : Forces 13 101 12 [1,6,0,0,3,0,4,5,11,0,8,2] [] Required := by
  refine priced 10002 [(222,p 0x19314918a40c51c992629134518828c2),(445,p 0x19314918a40c51c99262912c518828c2),(222,p 0x19314916a40a51c99262912c518828c2)] ?_
  decide +kernel

theorem step305940 : Forces 13 101 13 [1,6,0,0,3,0,4,5,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step305941 : Forces 13 101 13 [1,6,12,0,3,0,4,5,0,11,8,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step378755 : Forces 13 101 14 [1,6,0,12,3,0,4,5,0,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step378756 : Forces 13 101 14 [1,6,13,12,3,0,4,5,0,11,8,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step378757 : Forces 13 101 14 [1,6,0,12,3,13,4,5,0,11,8,2] [] Required := by
  refine priced 10003 [(256,p 0xc98940b49c4a4c34518828c2),(513,p 0xc94940a49c4a4c34518828c2),(257,p 0xc94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step378758 : Forces 13 101 14 [1,6,0,12,3,0,4,5,13,11,8,2] [] Required := by
  refine priced 11 [(1,p 0x4c831439882c518828c2),(2,p 0x631818c6)] ?_
  decide +kernel

theorem step305942 : Forces 13 101 13 [1,6,0,12,3,0,4,5,0,11,8,2] [] Required := by
  refine splitGap ?_ step378755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378756⟩, True.intro⟩, True.intro⟩, step378757⟩, True.intro⟩, True.intro⟩, step378758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305943 : Forces 13 101 13 [1,6,0,0,3,12,4,5,0,11,8,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step305944 : Forces 13 101 13 [1,6,0,0,3,0,4,5,12,11,8,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step213203 : Forces 13 101 12 [1,6,0,0,3,0,4,5,0,11,8,2] [] Required := by
  refine splitGap ?_ step305940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305941⟩, step305942⟩, True.intro⟩, step305943⟩, True.intro⟩, True.intro⟩, step305944⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136416 : Forces 13 101 11 [1,6,0,0,3,0,4,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step213198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213199⟩, step213200⟩, True.intro⟩, step213201⟩, True.intro⟩, True.intro⟩, step213202⟩, step213203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76286 : Forces 13 101 10 [1,6,0,0,3,0,4,5,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step136416
  decide +kernel

theorem step35958 : Forces 13 101 9 [1,6,0,0,3,0,4,5,0,0,8,2] [] Required := by
  refine advance 6 8 ?_ step76286
  decide +kernel

theorem step16055 : Forces 13 101 8 [1,6,0,0,3,0,4,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step35952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35953⟩, step35954⟩, True.intro⟩, step35955⟩, True.intro⟩, True.intro⟩, step35956⟩, step35957⟩, step35958⟩, True.intro⟩
  decide +kernel

theorem step7377 : Forces 13 101 7 [1,6,0,0,3,0,4,5,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step16055
  decide +kernel

theorem step16056 : Forces 13 101 8 [1,0,6,0,3,0,4,5,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f1483162882),(1,p 0xcb2c92940949c88e628d1083122082),(1,p 0x1965325281e318a14840e1882)] ?_
  decide +kernel

theorem step136417 : Forces 13 101 11 [1,7,6,0,3,0,4,5,0,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e4c831478a41852082902),(1,p 0x6596494a04a4e44731468841842082102),(1,p 0x32ca64a503c63142908)] ?_
  decide +kernel

theorem step136418 : Forces 13 101 11 [1,7,6,10,3,0,4,5,0,0,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step136419 : Forces 13 101 11 [1,7,6,0,3,10,4,5,0,0,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step136420 : Forces 13 101 11 [1,7,6,0,3,0,4,5,10,0,0,2] [] Required := by
  refine priced 9999 [(417,p 0x32c98a48c520628e54a31488e41852082902),(416,p 0x1964c52462904c831478a41852082902),(417,p 0x64a5282108)] ?_
  decide +kernel

theorem step136421 : Forces 13 101 11 [1,7,6,0,3,0,4,5,0,10,0,2] [] Required := by
  refine priced 13 [(1,p 0x3262d464a4a0524e44831468a41852082902),(1,p 0xc98b515292812939120c5162906)] ?_
  decide +kernel

theorem step213204 : Forces 13 101 12 [1,7,6,0,3,0,4,5,0,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step213205 : Forces 13 101 12 [1,7,6,11,3,0,4,5,0,0,10,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step213206 : Forces 13 101 12 [1,7,6,0,3,11,4,5,0,0,10,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step213207 : Forces 13 101 12 [1,7,6,0,3,0,4,5,11,0,10,2] [] Required := by
  refine priced 10002 [(222,p 0xc98a48c520628e4c931488c41852082902),(445,p 0xc98a48c520628e4c931488a41852082902),(222,p 0xc98a48b520528e4c931488a41852082902)] ?_
  decide +kernel

theorem step438951 : Forces 13 101 16 [1,7,6,0,3,0,4,5,0,11,10,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step438952 : Forces 13 101 16 [1,7,6,15,3,0,4,5,0,11,10,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step438953 : Forces 13 101 16 [1,7,6,0,3,15,4,5,0,11,10,2] [] Required := by
  refine priced 4 [(1,p 0x264a502527162906),(1,p 0x4a52)] ?_
  decide +kernel

theorem step446912 : Forces 13 101 17 [1,7,6,0,3,0,4,5,15,11,10,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step446913 : Forces 13 101 17 [1,7,6,16,3,0,4,5,15,11,10,2] [] Required := by
  refine priced 8 [(1,p 0x4483143988)] ?_
  decide +kernel

theorem step446914 : Forces 13 101 17 [1,7,6,0,3,16,4,5,15,11,10,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step438954 : Forces 13 101 16 [1,7,6,0,3,0,4,5,15,11,10,2] [] Required := by
  refine splitGap ?_ step446912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446913⟩, True.intro⟩, step446914⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419307 : Forces 13 101 15 [1,7,6,0,3,0,4,5,0,11,10,2] [] Required := by
  refine splitGap ?_ step438951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438952⟩, True.intro⟩, step438953⟩, True.intro⟩, True.intro⟩, step438954⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378759 : Forces 13 101 14 [1,7,6,0,3,0,4,5,0,11,10,2] [] Required := by
  refine advance 0 3 ?_ step419307
  decide +kernel

theorem step305945 : Forces 13 101 13 [1,7,6,0,3,0,4,5,0,11,10,2] [] Required := by
  refine advance 1 3 ?_ step378759
  decide +kernel

theorem step213208 : Forces 13 101 12 [1,7,6,0,3,0,4,5,0,11,10,2] [] Required := by
  refine advance 10 12 ?_ step305945
  decide +kernel

theorem step136422 : Forces 13 101 11 [1,7,6,0,3,0,4,5,0,0,10,2] [] Required := by
  refine splitGap ?_ step213204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213205⟩, True.intro⟩, step213206⟩, True.intro⟩, True.intro⟩, step213207⟩, step213208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76287 : Forces 13 101 10 [1,7,6,0,3,0,4,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step136417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136418⟩, True.intro⟩, step136419⟩, True.intro⟩, True.intro⟩, step136420⟩, step136421⟩, step136422⟩, True.intro⟩
  decide +kernel

theorem step35959 : Forces 13 101 9 [1,7,6,0,3,0,4,5,0,0,0,2] [] Required := by
  refine advance 6 8 ?_ step76287
  decide +kernel

theorem step16057 : Forces 13 101 8 [1,7,6,0,3,0,4,5,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step35959
  decide +kernel

theorem step16058 : Forces 13 101 8 [1,0,6,7,3,0,4,5,0,0,0,2] [] Required := by
  refine priced 10000 [(411,p 0x65964c4a0524e4c8314318818c3162882),(222,p 0x65964c4a04a4e4c8314318818c3162882),(126,p 0x32cb25a50252722418a18c4162882),(159,p 0x19657292812939120c5162882),(601,p 0xcb2992941118c50e1882),(32,p 0x32ca64a5018c60e1882),(31,p 0xcaa4a5218c60e1882),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step16059 : Forces 13 101 8 [1,0,6,0,3,7,4,5,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x19659252812938b1483122082),(1,p 0x19655252812938b14830e1882)] ?_
  decide +kernel

theorem step16060 : Forces 13 101 8 [1,0,6,0,3,0,4,5,7,0,0,2] [] Required := by
  refine priced 9998 [(166,p 0x659314918a40c51c992628f1883162882),(622,p 0x659314918a40a51c992628f1883162882),(166,p 0x659314918a40a51c88e628b1483162882),(125,p 0xc94a50f1cc50e1882)] ?_
  decide +kernel

theorem step16061 : Forces 13 101 8 [1,0,6,0,3,0,4,5,0,7,0,2] [] Required := by
  refine priced 10003 [(385,p 0x64c5a8c98940c49c99262911c83162882),(384,p 0x64c5a8c94940a49c890628d1483162882),(385,p 0x64c5a8a92940949c890628b14830e1882),(1154,p 0x316b0a1082)] ?_
  decide +kernel

theorem step16062 : Forces 13 101 8 [1,0,6,0,3,0,4,5,0,0,7,2] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step7378 : Forces 13 101 7 [1,0,6,0,3,0,4,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step16056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16057⟩, True.intro⟩, step16058⟩, True.intro⟩, step16059⟩, True.intro⟩, True.intro⟩, step16060⟩, step16061⟩, step16062⟩, True.intro⟩
  decide +kernel

theorem step7379 : Forces 13 101 7 [1,0,0,6,3,0,4,5,0,0,0,2] [] Required := by
  refine collision 3 5 6 8 9 ?_
  decide +kernel

theorem step7380 : Forces 13 101 7 [1,0,0,0,3,6,4,5,0,0,0,2] [] Required := by
  refine collision 4 6 6 8 9 ?_
  decide +kernel

theorem step7381 : Forces 13 101 7 [1,0,0,0,3,0,4,5,6,0,0,2] [] Required := by
  refine priced 10004 [(109,p 0xcb26292314818a39930c52689a3082),(181,p 0xcb26292314818a39324c51e5962882),(471,p 0x659314918a41320c51e5962882),(181,p 0x659314918a41320c51a5962882),(725,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step16063 : Forces 13 101 8 [1,0,0,0,3,0,4,5,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312812939320c51e5962882),(1,p 0xc98b51925281293911cc51a4922082),(1,p 0x64c5a8992940f18c51638e1882)] ?_
  decide +kernel

theorem step136423 : Forces 13 101 11 [1,7,0,0,3,0,4,5,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step136424 : Forces 13 101 11 [1,7,10,0,3,0,4,5,0,6,0,2] [] Required := by
  refine priced 9997 [(161,p 0x3262d464c4a0624e54a31489041862083102),(323,p 0x3262d464c4a0624e54931488e41852082902),(322,p 0x3262d464a4a0524e44831478a41852082902)] ?_
  decide +kernel

theorem step136425 : Forces 13 101 11 [1,7,0,10,3,0,4,5,0,6,0,2] [] Required := by
  refine priced 9998 [(345,p 0x3262d464c4a0624e549314418834518828c2),(689,p 0x3262d45ca4a0524e44831439882c518828c2),(173,p 0xc5ac20c6)] ?_
  decide +kernel

theorem step136426 : Forces 13 101 11 [1,7,0,0,3,10,4,5,0,6,0,2] [] Required := by
  refine priced 9998 [(93,p 0x3262d464c4a0624e312618929544818840c2),(185,p 0x3262d464c4a0624e312618929544718838c2),(92,p 0x3262d464c4a0524e292614929144718838c2),(1297,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step136427 : Forces 13 101 11 [1,7,0,0,3,0,4,5,10,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step213209 : Forces 13 101 12 [1,7,0,0,3,0,4,5,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step213210 : Forces 13 101 12 [1,7,11,0,3,0,4,5,0,6,10,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step213211 : Forces 13 101 12 [1,7,0,11,3,0,4,5,0,6,10,2] [] Required := by
  refine priced 10003 [(526,p 0x64c4a0524e4c8314418834518828c2),(527,p 0x64a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step213212 : Forces 13 101 12 [1,7,0,0,3,11,4,5,0,6,10,2] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step213213 : Forces 13 101 12 [1,7,0,0,3,0,4,5,11,6,10,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step136428 : Forces 13 101 11 [1,7,0,0,3,0,4,5,0,6,10,2] [] Required := by
  refine splitGap ?_ step213209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213210⟩, step213211⟩, True.intro⟩, step213212⟩, True.intro⟩, True.intro⟩, step213213⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76288 : Forces 13 101 10 [1,7,0,0,3,0,4,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step136423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136424⟩, step136425⟩, True.intro⟩, step136426⟩, True.intro⟩, True.intro⟩, step136427⟩, True.intro⟩, step136428⟩, True.intro⟩
  decide +kernel

theorem step35960 : Forces 13 101 9 [1,7,0,0,3,0,4,5,0,6,0,2] [] Required := by
  refine advance 6 8 ?_ step76288
  decide +kernel

theorem step16064 : Forces 13 101 8 [1,7,0,0,3,0,4,5,0,6,0,2] [] Required := by
  refine advance 0 2 ?_ step35960
  decide +kernel

theorem step16065 : Forces 13 101 8 [1,0,7,0,3,0,4,5,0,6,0,2] [] Required := by
  refine priced 10003 [(385,p 0x64c5a8c98940c49c99262911c83162882),(384,p 0x64c5a8c94940a49c890628d1483162882),(385,p 0x64c5a8a92940949c890628b14830e1882),(1154,p 0x316b0a1082)] ?_
  decide +kernel

theorem step16066 : Forces 13 101 8 [1,0,0,7,3,0,4,5,0,6,0,2] [] Required := by
  refine priced 50 [(2,p 0x64c5a8c98940c49c99062883106962882),(1,p 0x64c5a8c94940a49c89062883106962882),(2,p 0x64c5a8c94940a49c89062883105962882),(1,p 0x64c5a848a1082),(4,p 0x316b0a1082)] ?_
  decide +kernel

theorem step16067 : Forces 13 101 8 [1,0,0,0,3,7,4,5,0,6,0,2] [] Required := by
  refine priced 9999 [(86,p 0x64c5a8c98940c49c624c3125268a24082),(29,p 0x64c5a8c98940c49c624c2525268a24082),(86,p 0x64c5a8c98940c49c624c25251e79e3882),(891,p 0x19316a324a5025271a4922082),(431,p 0xc98b51325281638e1882)] ?_
  decide +kernel

theorem step16068 : Forces 13 101 8 [1,0,0,0,3,0,4,5,7,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41320c51e5962882),(1,p 0x19316a18b4911cc51a4922082),(1,p 0xc98b50f18c51638e1882)] ?_
  decide +kernel

theorem step16069 : Forces 13 101 8 [1,0,0,0,3,0,4,5,0,6,7,2] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step7382 : Forces 13 101 7 [1,0,0,0,3,0,4,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step16063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16064⟩, step16065⟩, step16066⟩, True.intro⟩, step16067⟩, True.intro⟩, True.intro⟩, step16068⟩, True.intro⟩, step16069⟩, True.intro⟩
  decide +kernel

theorem step16070 : Forces 13 101 8 [1,0,0,0,3,0,4,5,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x659312812939320c51e5962882),(1,p 0x65925281293911cc51a4922082),(1,p 0x32992940f18c51638e1882)] ?_
  decide +kernel

theorem step16071 : Forces 13 101 8 [1,7,0,0,3,0,4,5,0,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step16072 : Forces 13 101 8 [1,0,7,0,3,0,4,5,0,0,6,2] [] Required := by
  refine priced 9998 [(238,p 0x32c98940c49c992629120831a3082),(476,p 0x32c98940c49c99262911c83162882),(1429,p 0x294a0a1082),(476,p 0xa1082)] ?_
  decide +kernel

theorem step16073 : Forces 13 101 8 [1,0,0,7,3,0,4,5,0,0,6,2] [] Required := by
  refine priced 10003 [(57,p 0x32c98940c49c99262883106962882),(227,p 0x32c98940b49c89062883106962882),(511,p 0x32c98940949c89062883106962882),(228,p 0x32c98940949c89062873105962882),(57,p 0xc92948d18c50a1082),(170,p 0xa1082)] ?_
  decide +kernel

theorem step16074 : Forces 13 101 8 [1,0,0,0,3,7,4,5,0,0,6,2] [] Required := by
  refine priced 250 [(7,p 0x32c98940c49c624c25252289a3082),(4,p 0x32c98940c49c624c2525227962882),(12,p 0xca64a5025271648e1882),(5,p 0x65325281248e1882),(17,p 0x1725291238a1082),(23,p 0x1238a1082)] ?_
  decide +kernel

theorem step16075 : Forces 13 101 8 [1,0,0,0,3,0,4,5,7,0,6,2] [] Required := by
  refine priced 10000 [(667,p 0x326292314818a39324c51e5962882),(166,p 0x326292314818a39324c51e5922082),(334,p 0x20c61248e1882),(333,p 0x1cc61238e1882),(500,p 0x1238a1082)] ?_
  decide +kernel

theorem step16076 : Forces 13 101 8 [1,0,0,0,3,0,4,5,0,7,6,2] [] Required := by
  refine priced 10003 [(702,p 0x19312818939324c5227962882),(87,p 0x12948f1cc51638e1882),(88,p 0x12948f18c51638a1082),(263,p 0x18c61638a1082),(1667,p 0x38a1082)] ?_
  decide +kernel

theorem step7383 : Forces 13 101 7 [1,0,0,0,3,0,4,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step16070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16071⟩, step16072⟩, step16073⟩, True.intro⟩, step16074⟩, True.intro⟩, True.intro⟩, step16075⟩, step16076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2939 : Forces 13 101 6 [1,0,0,0,3,0,4,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step7376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7377⟩, step7378⟩, step7379⟩, True.intro⟩, step7380⟩, True.intro⟩, True.intro⟩, step7381⟩, step7382⟩, step7383⟩, True.intro⟩
  decide +kernel

end Pure13L101
