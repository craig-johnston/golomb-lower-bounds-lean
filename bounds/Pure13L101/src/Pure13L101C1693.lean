import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step43153 : Forces 13 101 9 [1,0,0,0,6,0,7,4,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x659312812939320c51e5962882),(1,p 0x65925281293911cc51a4922082),(1,p 0x32992940f18c51638e1882)] ?_
  decide +kernel

theorem step152614 : Forces 13 101 11 [1,8,0,0,6,0,7,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step328259 : Forces 13 101 13 [1,8,10,0,6,0,7,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step328260 : Forces 13 101 13 [1,8,10,12,6,0,7,4,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step328261 : Forces 13 101 13 [1,8,10,0,6,12,7,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step393947 : Forces 13 101 14 [1,8,10,0,6,0,7,4,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step393948 : Forces 13 101 14 [1,8,10,13,6,0,7,4,12,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step393949 : Forces 13 101 14 [1,8,10,0,6,13,7,4,12,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step393950 : Forces 13 101 14 [1,8,10,0,6,0,7,4,12,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step328262 : Forces 13 101 13 [1,8,10,0,6,0,7,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step393947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step393948⟩, True.intro⟩, step393949⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393951 : Forces 13 101 14 [1,8,10,0,6,0,7,4,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step393952 : Forces 13 101 14 [1,8,10,13,6,0,7,4,0,12,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step393953 : Forces 13 101 14 [1,8,10,0,6,13,7,4,0,12,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step393954 : Forces 13 101 14 [1,8,10,0,6,0,7,4,13,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step328263 : Forces 13 101 13 [1,8,10,0,6,0,7,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step393951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step393952⟩, True.intro⟩, step393953⟩, True.intro⟩, True.intro⟩, step393954⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233305 : Forces 13 101 12 [1,8,10,0,6,0,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step328259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328260⟩, True.intro⟩, step328261⟩, True.intro⟩, True.intro⟩, step328262⟩, step328263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152615 : Forces 13 101 11 [1,8,10,0,6,0,7,4,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step233305
  decide +kernel

theorem step328264 : Forces 13 101 13 [1,8,0,10,6,0,7,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step393955 : Forces 13 101 14 [1,8,12,10,6,0,7,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step393956 : Forces 13 101 14 [1,8,12,10,6,13,7,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step428117 : Forces 13 101 15 [1,8,12,10,6,0,7,4,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step428118 : Forces 13 101 15 [1,8,12,10,6,14,7,4,13,0,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step428119 : Forces 13 101 15 [1,8,12,10,6,0,7,4,13,14,3,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step393957 : Forces 13 101 14 [1,8,12,10,6,0,7,4,13,0,3,2] [] Required := by
  refine splitGap ?_ step428117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428118⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393958 : Forces 13 101 14 [1,8,12,10,6,0,7,4,0,13,3,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step328265 : Forces 13 101 13 [1,8,12,10,6,0,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step393955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393956⟩, True.intro⟩, True.intro⟩, step393957⟩, step393958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393959 : Forces 13 101 14 [1,8,0,10,6,12,7,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step393960 : Forces 13 101 14 [1,8,13,10,6,12,7,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step393961 : Forces 13 101 14 [1,8,0,10,6,12,7,4,13,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520628e3c518828c2),(834,p 0x18c6)] ?_
  decide +kernel

theorem step393962 : Forces 13 101 14 [1,8,0,10,6,12,7,4,0,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step328266 : Forces 13 101 13 [1,8,0,10,6,12,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step393959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393960⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393961⟩, step393962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328267 : Forces 13 101 13 [1,8,0,10,6,0,7,4,12,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step393963 : Forces 13 101 14 [1,8,0,10,6,0,7,4,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step428120 : Forces 13 101 15 [1,8,13,10,6,0,7,4,0,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step428121 : Forces 13 101 15 [1,8,13,10,6,14,7,4,0,12,3,2] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step428122 : Forces 13 101 15 [1,8,13,10,6,0,7,4,14,12,3,2] [] Required := by
  refine collision 1 4 8 12 31 ?_
  decide +kernel

theorem step393964 : Forces 13 101 14 [1,8,13,10,6,0,7,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step428120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428121⟩, True.intro⟩, True.intro⟩, step428122⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428123 : Forces 13 101 15 [1,8,0,10,6,13,7,4,0,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step428124 : Forces 13 101 15 [1,8,14,10,6,13,7,4,0,12,3,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step428125 : Forces 13 101 15 [1,8,0,10,6,13,7,4,14,12,3,2] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step393965 : Forces 13 101 14 [1,8,0,10,6,13,7,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step428123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428124⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428125⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393966 : Forces 13 101 14 [1,8,0,10,6,0,7,4,13,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step328268 : Forces 13 101 13 [1,8,0,10,6,0,7,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step393963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393964⟩, True.intro⟩, True.intro⟩, step393965⟩, True.intro⟩, True.intro⟩, step393966⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233306 : Forces 13 101 12 [1,8,0,10,6,0,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step328264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328265⟩, True.intro⟩, True.intro⟩, step328266⟩, True.intro⟩, True.intro⟩, step328267⟩, step328268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152616 : Forces 13 101 11 [1,8,0,10,6,0,7,4,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step233306
  decide +kernel

theorem step328269 : Forces 13 101 13 [1,8,0,0,6,10,7,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step328270 : Forces 13 101 13 [1,8,12,0,6,10,7,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step393967 : Forces 13 101 14 [1,8,0,12,6,10,7,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step393968 : Forces 13 101 14 [1,8,13,12,6,10,7,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step393969 : Forces 13 101 14 [1,8,0,12,6,10,7,4,13,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step393970 : Forces 13 101 14 [1,8,0,12,6,10,7,4,0,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step328271 : Forces 13 101 13 [1,8,0,12,6,10,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step393967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393968⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393969⟩, step393970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328272 : Forces 13 101 13 [1,8,0,0,6,10,7,4,12,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step328273 : Forces 13 101 13 [1,8,0,0,6,10,7,4,0,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step233307 : Forces 13 101 12 [1,8,0,0,6,10,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step328269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328270⟩, step328271⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328272⟩, step328273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152617 : Forces 13 101 11 [1,8,0,0,6,10,7,4,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step233307
  decide +kernel

theorem step152618 : Forces 13 101 11 [1,8,0,0,6,0,7,4,10,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992629134518828c2)] ?_
  decide +kernel

theorem step328274 : Forces 13 101 13 [1,8,0,0,6,0,7,4,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step428126 : Forces 13 101 15 [1,8,12,0,6,0,7,4,0,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step428127 : Forces 13 101 15 [1,8,12,14,6,0,7,4,0,10,3,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step428128 : Forces 13 101 15 [1,8,12,0,6,14,7,4,0,10,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step428129 : Forces 13 101 15 [1,8,12,0,6,0,7,4,14,10,3,2] [] Required := by
  refine priced 9999 [(833,p 0x4c831478a41852082902),(417,p 0x1120c5162906)] ?_
  decide +kernel

theorem step393971 : Forces 13 101 14 [1,8,12,0,6,0,7,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step428126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428127⟩, True.intro⟩, step428128⟩, True.intro⟩, True.intro⟩, step428129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328275 : Forces 13 101 13 [1,8,12,0,6,0,7,4,0,10,3,2] [] Required := by
  refine advance 9 11 ?_ step393971
  decide +kernel

theorem step428130 : Forces 13 101 15 [1,8,0,12,6,0,7,4,0,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step448830 : Forces 13 101 17 [1,8,14,12,6,0,7,4,0,10,3,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step448831 : Forces 13 101 17 [1,8,14,12,6,16,7,4,0,10,3,2] [] Required := by
  refine collision 0 3 5 7 23 ?_
  decide +kernel

theorem step448832 : Forces 13 101 17 [1,8,14,12,6,0,7,4,16,10,3,2] [] Required := by
  refine collision 2 4 8 10 26 ?_
  decide +kernel

theorem step442920 : Forces 13 101 16 [1,8,14,12,6,0,7,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step448830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448831⟩, True.intro⟩, True.intro⟩, step448832⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428131 : Forces 13 101 15 [1,8,14,12,6,0,7,4,0,10,3,2] [] Required := by
  refine advance 9 12 ?_ step442920
  decide +kernel

theorem step448833 : Forces 13 101 17 [1,8,0,12,6,14,7,4,0,10,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448834 : Forces 13 101 17 [1,8,16,12,6,14,7,4,0,10,3,2] [] Required := by
  refine collision 0 3 5 8 25 ?_
  decide +kernel

theorem step448835 : Forces 13 101 17 [1,8,0,12,6,14,7,4,16,10,3,2] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step442921 : Forces 13 101 16 [1,8,0,12,6,14,7,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step448833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448834⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448835⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428132 : Forces 13 101 15 [1,8,0,12,6,14,7,4,0,10,3,2] [] Required := by
  refine advance 9 12 ?_ step442921
  decide +kernel

theorem step428133 : Forces 13 101 15 [1,8,0,12,6,0,7,4,14,10,3,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step393972 : Forces 13 101 14 [1,8,0,12,6,0,7,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step428130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428131⟩, True.intro⟩, True.intro⟩, step428132⟩, True.intro⟩, True.intro⟩, step428133⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328276 : Forces 13 101 13 [1,8,0,12,6,0,7,4,0,10,3,2] [] Required := by
  refine advance 9 11 ?_ step393972
  decide +kernel

theorem step428134 : Forces 13 101 15 [1,8,0,0,6,12,7,4,0,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step428135 : Forces 13 101 15 [1,8,14,0,6,12,7,4,0,10,3,2] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step448836 : Forces 13 101 17 [1,8,0,14,6,12,7,4,0,10,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448837 : Forces 13 101 17 [1,8,16,14,6,12,7,4,0,10,3,2] [] Required := by
  refine collision 0 3 4 7 25 ?_
  decide +kernel

theorem step448838 : Forces 13 101 17 [1,8,0,14,6,12,7,4,16,10,3,2] [] Required := by
  refine collision 4 8 8 11 29 ?_
  decide +kernel

theorem step442922 : Forces 13 101 16 [1,8,0,14,6,12,7,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step448836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448837⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448838⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428136 : Forces 13 101 15 [1,8,0,14,6,12,7,4,0,10,3,2] [] Required := by
  refine advance 9 12 ?_ step442922
  decide +kernel

theorem step428137 : Forces 13 101 15 [1,8,0,0,6,12,7,4,14,10,3,2] [] Required := by
  refine collision 4 8 8 12 29 ?_
  decide +kernel

theorem step393973 : Forces 13 101 14 [1,8,0,0,6,12,7,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step428134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428135⟩, step428136⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428137⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328277 : Forces 13 101 13 [1,8,0,0,6,12,7,4,0,10,3,2] [] Required := by
  refine advance 9 11 ?_ step393973
  decide +kernel

theorem step328278 : Forces 13 101 13 [1,8,0,0,6,0,7,4,12,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step233308 : Forces 13 101 12 [1,8,0,0,6,0,7,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step328274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328275⟩, step328276⟩, True.intro⟩, step328277⟩, True.intro⟩, True.intro⟩, step328278⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152619 : Forces 13 101 11 [1,8,0,0,6,0,7,4,0,10,3,2] [] Required := by
  refine advance 6 8 ?_ step233308
  decide +kernel

theorem step89725 : Forces 13 101 10 [1,8,0,0,6,0,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152615⟩, step152616⟩, True.intro⟩, step152617⟩, True.intro⟩, True.intro⟩, step152618⟩, step152619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43154 : Forces 13 101 9 [1,8,0,0,6,0,7,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step89725
  decide +kernel

theorem step89726 : Forces 13 101 10 [1,0,8,0,6,0,7,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step328279 : Forces 13 101 13 [1,9,8,0,6,0,7,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step328280 : Forces 13 101 13 [1,9,8,12,6,0,7,4,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step328281 : Forces 13 101 13 [1,9,8,0,6,12,7,4,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step393974 : Forces 13 101 14 [1,9,8,0,6,0,7,4,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step428138 : Forces 13 101 15 [1,9,8,13,6,0,7,4,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step428139 : Forces 13 101 15 [1,9,8,13,6,14,7,4,12,0,3,2] [] Required := by
  refine collision 0 5 5 9 37 ?_
  decide +kernel

theorem step428140 : Forces 13 101 15 [1,9,8,13,6,0,7,4,12,14,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step393975 : Forces 13 101 14 [1,9,8,13,6,0,7,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step428138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428139⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428141 : Forces 13 101 15 [1,9,8,0,6,13,7,4,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step428142 : Forces 13 101 15 [1,9,8,14,6,13,7,4,12,0,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step428143 : Forces 13 101 15 [1,9,8,0,6,13,7,4,12,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step393976 : Forces 13 101 14 [1,9,8,0,6,13,7,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step428141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428142⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393977 : Forces 13 101 14 [1,9,8,0,6,0,7,4,12,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step328282 : Forces 13 101 13 [1,9,8,0,6,0,7,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step393974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step393975⟩, True.intro⟩, step393976⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328283 : Forces 13 101 13 [1,9,8,0,6,0,7,4,0,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step233309 : Forces 13 101 12 [1,9,8,0,6,0,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step328279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328280⟩, True.intro⟩, step328281⟩, True.intro⟩, True.intro⟩, step328282⟩, step328283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152620 : Forces 13 101 11 [1,9,8,0,6,0,7,4,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step233309
  decide +kernel

theorem step89727 : Forces 13 101 10 [1,9,8,0,6,0,7,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step152620
  decide +kernel

theorem step152621 : Forces 13 101 11 [1,0,8,9,6,0,7,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step152622 : Forces 13 101 11 [1,10,8,9,6,0,7,4,0,0,3,2] [] Required := by
  refine collision 0 2 6 8 11 ?_
  decide +kernel

theorem step152623 : Forces 13 101 11 [1,0,8,9,6,10,7,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step152624 : Forces 13 101 11 [1,0,8,9,6,0,7,4,10,0,3,2] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520628e4c931441881cc3162882),(277,p 0xc98a48c520628e4c8314398818c3162882)] ?_
  decide +kernel

theorem step152625 : Forces 13 101 11 [1,0,8,9,6,0,7,4,0,10,3,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step89728 : Forces 13 101 10 [1,0,8,9,6,0,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152622⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152623⟩, True.intro⟩, True.intro⟩, step152624⟩, step152625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89729 : Forces 13 101 10 [1,0,8,0,6,9,7,4,0,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x1964c4a0624e25261292911c83162882),(833,p 0x653252812938b10830e1882),(417,p 0x32992940b10830e1882),(416,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step89730 : Forces 13 101 10 [1,0,8,0,6,0,7,4,9,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c992628f1883162882),(834,p 0x318c10840a1082)] ?_
  decide +kernel

theorem step152626 : Forces 13 101 11 [1,0,8,0,6,0,7,4,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step152627 : Forces 13 101 11 [1,10,8,0,6,0,7,4,0,9,3,2] [] Required := by
  refine collision 0 2 6 8 11 ?_
  decide +kernel

theorem step152628 : Forces 13 101 11 [1,0,8,10,6,0,7,4,0,9,3,2] [] Required := by
  refine priced 9998 [(769,p 0x64c4a0624e4c8314418820c3162882),(1923,p 0xa1082)] ?_
  decide +kernel

theorem step152629 : Forces 13 101 11 [1,0,8,0,6,10,7,4,0,9,3,2] [] Required := by
  refine priced 10003 [(313,p 0x64c4a0624e29261292911c83162882),(312,p 0x19292812938b14830e1882),(1562,p 0x992940b10830e1882)] ?_
  decide +kernel

theorem step152630 : Forces 13 101 11 [1,0,8,0,6,0,7,4,10,9,3,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step89731 : Forces 13 101 10 [1,0,8,0,6,0,7,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step152626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152627⟩, True.intro⟩, step152628⟩, True.intro⟩, step152629⟩, True.intro⟩, True.intro⟩, step152630⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43155 : Forces 13 101 9 [1,0,8,0,6,0,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step89726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89727⟩, True.intro⟩, step89728⟩, True.intro⟩, step89729⟩, True.intro⟩, True.intro⟩, step89730⟩, step89731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89732 : Forces 13 101 10 [1,0,0,8,6,0,7,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c99062873105962882),(1,p 0x32c92940949c88e62863104922082),(1,p 0xca64a503c631438e1882)] ?_
  decide +kernel

theorem step328284 : Forces 13 101 13 [1,9,0,8,6,0,7,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step393978 : Forces 13 101 14 [1,9,12,8,6,0,7,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step393979 : Forces 13 101 14 [1,9,12,8,6,13,7,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step393980 : Forces 13 101 14 [1,9,12,8,6,0,7,4,13,0,3,2] [] Required := by
  refine priced 10004 [(217,p 0x19314918a40c51c99262883103986),(435,p 0x19314918a40c51c99062883103186),(218,p 0x19314918a40a51c99062883103186)] ?_
  decide +kernel

theorem step442923 : Forces 13 101 16 [1,9,12,8,6,0,7,4,0,13,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step442924 : Forces 13 101 16 [1,9,12,8,6,15,7,4,0,13,3,2] [] Required := by
  refine collision 2 5 5 8 26 ?_
  decide +kernel

theorem step442925 : Forces 13 101 16 [1,9,12,8,6,0,7,4,15,13,3,2] [] Required := by
  refine collision 1 5 7 11 35 ?_
  decide +kernel

theorem step428144 : Forces 13 101 15 [1,9,12,8,6,0,7,4,0,13,3,2] [] Required := by
  refine splitGap ?_ step442923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442924⟩, True.intro⟩, True.intro⟩, step442925⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393981 : Forces 13 101 14 [1,9,12,8,6,0,7,4,0,13,3,2] [] Required := by
  refine advance 3 5 ?_ step428144
  decide +kernel

theorem step328285 : Forces 13 101 13 [1,9,12,8,6,0,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step393978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393979⟩, True.intro⟩, True.intro⟩, step393980⟩, step393981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393982 : Forces 13 101 14 [1,9,0,8,6,12,7,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step393983 : Forces 13 101 14 [1,9,13,8,6,12,7,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step393984 : Forces 13 101 14 [1,9,0,8,6,12,7,4,13,0,3,2] [] Required := by
  refine priced 9999 [(952,p 0x64c524629034518828c2),(477,p 0xc52818c6)] ?_
  decide +kernel

theorem step393985 : Forces 13 101 14 [1,9,0,8,6,12,7,4,0,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step328286 : Forces 13 101 13 [1,9,0,8,6,12,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step393982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393984⟩, step393985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328287 : Forces 13 101 13 [1,9,0,8,6,0,7,4,12,0,3,2] [] Required := by
  refine priced 9999 [(286,p 0xc98a48c520628e4c931441883c518828c2),(285,p 0xc98a48c520628e4c931441882c518828c2),(286,p 0xc98a48c5205a8e4c931441882c518828c2)] ?_
  decide +kernel

theorem step393986 : Forces 13 101 14 [1,9,0,8,6,0,7,4,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step448839 : Forces 13 101 17 [1,9,13,8,6,0,7,4,0,12,3,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step448840 : Forces 13 101 17 [1,9,13,8,6,16,7,4,0,12,3,2] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step448841 : Forces 13 101 17 [1,9,13,8,6,0,7,4,16,12,3,2] [] Required := by
  refine collision 0 4 8 11 31 ?_
  decide +kernel

theorem step442926 : Forces 13 101 16 [1,9,13,8,6,0,7,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step448839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448840⟩, True.intro⟩, True.intro⟩, step448841⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428145 : Forces 13 101 15 [1,9,13,8,6,0,7,4,0,12,3,2] [] Required := by
  refine advance 9 11 ?_ step442926
  decide +kernel

theorem step393987 : Forces 13 101 14 [1,9,13,8,6,0,7,4,0,12,3,2] [] Required := by
  refine advance 3 5 ?_ step428145
  decide +kernel

theorem step448842 : Forces 13 101 17 [1,9,0,8,6,13,7,4,0,12,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448843 : Forces 13 101 17 [1,9,16,8,6,13,7,4,0,12,3,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step448844 : Forces 13 101 17 [1,9,0,8,6,13,7,4,16,12,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step442927 : Forces 13 101 16 [1,9,0,8,6,13,7,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step448842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448843⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428146 : Forces 13 101 15 [1,9,0,8,6,13,7,4,0,12,3,2] [] Required := by
  refine advance 9 11 ?_ step442927
  decide +kernel

theorem step393988 : Forces 13 101 14 [1,9,0,8,6,13,7,4,0,12,3,2] [] Required := by
  refine advance 3 5 ?_ step428146
  decide +kernel

theorem step393989 : Forces 13 101 14 [1,9,0,8,6,0,7,4,13,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step328288 : Forces 13 101 13 [1,9,0,8,6,0,7,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step393986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393987⟩, True.intro⟩, True.intro⟩, step393988⟩, True.intro⟩, True.intro⟩, step393989⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233310 : Forces 13 101 12 [1,9,0,8,6,0,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step328284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328285⟩, True.intro⟩, True.intro⟩, step328286⟩, True.intro⟩, True.intro⟩, step328287⟩, step328288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152631 : Forces 13 101 11 [1,9,0,8,6,0,7,4,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step233310
  decide +kernel

theorem step89733 : Forces 13 101 10 [1,9,0,8,6,0,7,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step152631
  decide +kernel

theorem step152632 : Forces 13 101 11 [1,0,9,8,6,0,7,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step152633 : Forces 13 101 11 [1,10,9,8,6,0,7,4,0,0,3,2] [] Required := by
  refine collision 0 2 6 8 11 ?_
  decide +kernel

theorem step152634 : Forces 13 101 11 [1,0,9,8,6,10,7,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step152635 : Forces 13 101 11 [1,0,9,8,6,0,7,4,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step152636 : Forces 13 101 11 [1,0,9,8,6,0,7,4,0,10,3,2] [] Required := by
  refine priced 9998 [(769,p 0x64c4a0624e4c8314418820c3162882),(1923,p 0xa1082)] ?_
  decide +kernel

theorem step89734 : Forces 13 101 10 [1,0,9,8,6,0,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152633⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152634⟩, True.intro⟩, True.intro⟩, step152635⟩, step152636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89735 : Forces 13 101 10 [1,0,0,8,6,9,7,4,0,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0xcb26250312712930949479a3082),(666,p 0x6494a448a1082)] ?_
  decide +kernel

theorem step89736 : Forces 13 101 10 [1,0,0,8,6,0,7,4,9,0,3,2] [] Required := by
  refine priced 10000 [(909,p 0x19314918a40b51c99062883106962882),(455,p 0x48a1082)] ?_
  decide +kernel

theorem step89737 : Forces 13 101 10 [1,0,0,8,6,0,7,4,0,9,3,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step43156 : Forces 13 101 9 [1,0,0,8,6,0,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step89732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89733⟩, step89734⟩, True.intro⟩, True.intro⟩, step89735⟩, True.intro⟩, True.intro⟩, step89736⟩, step89737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43157 : Forces 13 101 9 [1,0,0,0,6,8,7,4,0,0,3,2] [] Required := by
  refine priced 10000 [(327,p 0x32c98940c49c624c31252689e3882),(73,p 0x32c94940949c4a4c25252689e3882),(1200,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step43158 : Forces 13 101 9 [1,0,0,0,6,0,7,4,8,0,3,2] [] Required := by
  refine priced 9998 [(556,p 0x326292314818a39324c5227962882),(277,p 0x326292314818a39324c51e5962882),(1389,p 0x38a1082)] ?_
  decide +kernel

theorem step43159 : Forces 13 101 9 [1,0,0,0,6,0,7,4,0,8,3,2] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step19323 : Forces 13 101 8 [1,0,0,0,6,0,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step43153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43154⟩, step43155⟩, step43156⟩, True.intro⟩, step43157⟩, True.intro⟩, True.intro⟩, step43158⟩, step43159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43160 : Forces 13 101 9 [1,0,0,0,6,0,0,4,7,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904d320c51e5962882),(1,p 0x3262924d11cc51a4922082),(1,p 0x629444f18c51638e1882)] ?_
  decide +kernel

theorem step152637 : Forces 13 101 11 [1,8,0,0,6,0,0,4,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step328289 : Forces 13 101 13 [1,8,10,0,6,0,0,4,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step328290 : Forces 13 101 13 [1,8,10,12,6,0,0,4,7,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step328291 : Forces 13 101 13 [1,8,10,0,6,12,0,4,7,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step393990 : Forces 13 101 14 [1,8,10,0,6,0,12,4,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step393991 : Forces 13 101 14 [1,8,10,13,6,0,12,4,7,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step393992 : Forces 13 101 14 [1,8,10,0,6,13,12,4,7,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step393993 : Forces 13 101 14 [1,8,10,0,6,0,12,4,7,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step328292 : Forces 13 101 13 [1,8,10,0,6,0,12,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step393990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step393991⟩, True.intro⟩, step393992⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328293 : Forces 13 101 13 [1,8,10,0,6,0,0,4,7,12,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step233311 : Forces 13 101 12 [1,8,10,0,6,0,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step328289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328290⟩, True.intro⟩, step328291⟩, step328292⟩, True.intro⟩, True.intro⟩, step328293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152638 : Forces 13 101 11 [1,8,10,0,6,0,0,4,7,0,3,2] [] Required := by
  refine advance 7 9 ?_ step233311
  decide +kernel

theorem step152639 : Forces 13 101 11 [1,8,0,10,6,0,0,4,7,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x19314918a4154c9314398834518828c2),(527,p 0x19314918a4134c831431882c518828c2)] ?_
  decide +kernel

theorem step328294 : Forces 13 101 13 [1,8,0,0,6,10,0,4,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step393994 : Forces 13 101 14 [1,8,12,0,6,10,0,4,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step428147 : Forces 13 101 15 [1,8,12,13,6,10,0,4,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428148 : Forces 13 101 15 [1,8,12,13,6,10,14,4,7,0,3,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step428149 : Forces 13 101 15 [1,8,12,13,6,10,0,4,7,14,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step393995 : Forces 13 101 14 [1,8,12,13,6,10,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step428147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428148⟩, True.intro⟩, True.intro⟩, step428149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428150 : Forces 13 101 15 [1,8,12,0,6,10,13,4,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step428151 : Forces 13 101 15 [1,8,12,14,6,10,13,4,7,0,3,2] [] Required := by
  refine collision 1 4 5 9 34 ?_
  decide +kernel

theorem step428152 : Forces 13 101 15 [1,8,12,0,6,10,13,4,7,14,3,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step393996 : Forces 13 101 14 [1,8,12,0,6,10,13,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step428150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428151⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393997 : Forces 13 101 14 [1,8,12,0,6,10,0,4,7,13,3,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step328295 : Forces 13 101 13 [1,8,12,0,6,10,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step393994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step393995⟩, True.intro⟩, True.intro⟩, step393996⟩, True.intro⟩, True.intro⟩, step393997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393998 : Forces 13 101 14 [1,8,0,12,6,10,0,4,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step428153 : Forces 13 101 15 [1,8,13,12,6,10,0,4,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428154 : Forces 13 101 15 [1,8,13,12,6,10,14,4,7,0,3,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step428155 : Forces 13 101 15 [1,8,13,12,6,10,0,4,7,14,3,2] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step393999 : Forces 13 101 14 [1,8,13,12,6,10,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step428153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428154⟩, True.intro⟩, True.intro⟩, step428155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394000 : Forces 13 101 14 [1,8,0,12,6,10,13,4,7,0,3,2] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step394001 : Forces 13 101 14 [1,8,0,12,6,10,0,4,7,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step328296 : Forces 13 101 13 [1,8,0,12,6,10,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step393998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393999⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394000⟩, True.intro⟩, True.intro⟩, step394001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328297 : Forces 13 101 13 [1,8,0,0,6,10,12,4,7,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step328298 : Forces 13 101 13 [1,8,0,0,6,10,0,4,7,12,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step233312 : Forces 13 101 12 [1,8,0,0,6,10,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step328294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328295⟩, step328296⟩, True.intro⟩, True.intro⟩, step328297⟩, True.intro⟩, True.intro⟩, step328298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152640 : Forces 13 101 11 [1,8,0,0,6,10,0,4,7,0,3,2] [] Required := by
  refine advance 7 9 ?_ step233312
  decide +kernel

theorem step152641 : Forces 13 101 11 [1,8,0,0,6,0,10,4,7,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c992628f34518828c2),(834,p 0x18c61218c6)] ?_
  decide +kernel

theorem step152642 : Forces 13 101 11 [1,8,0,0,6,0,0,4,7,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step89738 : Forces 13 101 10 [1,8,0,0,6,0,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step152637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152638⟩, step152639⟩, True.intro⟩, step152640⟩, step152641⟩, True.intro⟩, True.intro⟩, step152642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43161 : Forces 13 101 9 [1,8,0,0,6,0,0,4,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step89738
  decide +kernel

theorem step43162 : Forces 13 101 9 [1,0,8,0,6,0,0,4,7,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x32629231482a992628d1883162882)] ?_
  decide +kernel

theorem step43163 : Forces 13 101 9 [1,0,0,8,6,0,0,4,7,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482699062873105962882)] ?_
  decide +kernel

theorem step43164 : Forces 13 101 9 [1,0,0,0,6,8,0,4,7,0,3,2] [] Required := by
  refine priced 10000 [(270,p 0x32629231482a49cc24e51a6962882),(541,p 0x32629231482649cc24e51a6962882),(270,p 0x32629231482649cc24e51a5922082)] ?_
  decide +kernel

theorem step43165 : Forces 13 101 9 [1,0,0,0,6,0,8,4,7,0,3,2] [] Required := by
  refine priced 9998 [(556,p 0x326292314818a39324c5227962882),(277,p 0x326292314818a39324c51e5962882),(1389,p 0x38a1082)] ?_
  decide +kernel

theorem step43166 : Forces 13 101 9 [1,0,0,0,6,0,0,4,7,8,3,2] [] Required := by
  refine collision 7 9 9 11 11 ?_
  decide +kernel

theorem step19324 : Forces 13 101 8 [1,0,0,0,6,0,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step43160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43161⟩, step43162⟩, step43163⟩, True.intro⟩, step43164⟩, step43165⟩, True.intro⟩, True.intro⟩, step43166⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
