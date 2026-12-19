import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step29813 : Forces 13 101 9 [1,0,0,0,3,0,5,7,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x659312812939320c51e5962882),(1,p 0x65925281293911cc51a4922082),(1,p 0x32992940f18c51638e1882)] ?_
  decide +kernel

theorem step117233 : Forces 13 101 11 [1,8,0,0,3,0,5,7,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step186956 : Forces 13 101 12 [1,8,10,0,3,0,5,7,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step186957 : Forces 13 101 12 [1,8,10,11,3,0,5,7,0,0,2,4] [] Required := by
  refine priced 8 [(1,p 0x1964b4a04a4e4483143988)] ?_
  decide +kernel

theorem step186958 : Forces 13 101 12 [1,8,10,0,3,11,5,7,0,0,2,4] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step186959 : Forces 13 101 12 [1,8,10,0,3,0,5,7,11,0,2,4] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step409967 : Forces 13 101 15 [1,8,10,0,3,0,5,7,0,11,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step409968 : Forces 13 101 15 [1,8,10,14,3,0,5,7,0,11,2,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step409969 : Forces 13 101 15 [1,8,10,0,3,14,5,7,0,11,2,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step409970 : Forces 13 101 15 [1,8,10,0,3,0,5,7,14,11,2,4] [] Required := by
  refine priced 9999 [(833,p 0x4c831478a41852082902),(834,p 0x3c63142908)] ?_
  decide +kernel

theorem step361098 : Forces 13 101 14 [1,8,10,0,3,0,5,7,0,11,2,4] [] Required := by
  refine splitGap ?_ step409967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409968⟩, True.intro⟩, step409969⟩, True.intro⟩, True.intro⟩, step409970⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275255 : Forces 13 101 13 [1,8,10,0,3,0,5,7,0,11,2,4] [] Required := by
  refine advance 9 11 ?_ step361098
  decide +kernel

theorem step186960 : Forces 13 101 12 [1,8,10,0,3,0,5,7,0,11,2,4] [] Required := by
  refine advance 6 8 ?_ step275255
  decide +kernel

theorem step117234 : Forces 13 101 11 [1,8,10,0,3,0,5,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step186956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186957⟩, True.intro⟩, step186958⟩, True.intro⟩, True.intro⟩, step186959⟩, step186960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117235 : Forces 13 101 11 [1,8,0,10,3,0,5,7,0,0,2,4] [] Required := by
  refine priced 10003 [(351,p 0x1964c4a05a4e4c8314418834518828c2),(702,p 0x1964b4a04a4e44831439882c518828c2),(175,p 0x324a523c631418c6)] ?_
  decide +kernel

theorem step117236 : Forces 13 101 11 [1,8,0,0,3,10,5,7,0,0,2,4] [] Required := by
  refine priced 10002 [(513,p 0x1964c4a05a4e252612929134618830c2),(256,p 0x32b92940d1c318818c2),(1026,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step117237 : Forces 13 101 11 [1,8,0,0,3,0,5,7,10,0,2,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992629134518828c2)] ?_
  decide +kernel

theorem step117238 : Forces 13 101 11 [1,8,0,0,3,0,5,7,0,10,2,4] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step63460 : Forces 13 101 10 [1,8,0,0,3,0,5,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step117233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117234⟩, step117235⟩, True.intro⟩, step117236⟩, True.intro⟩, True.intro⟩, step117237⟩, step117238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29814 : Forces 13 101 9 [1,8,0,0,3,0,5,7,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step63460
  decide +kernel

theorem step63461 : Forces 13 101 10 [1,0,8,0,3,0,5,7,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step186961 : Forces 13 101 12 [1,9,8,0,3,0,5,7,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step186962 : Forces 13 101 12 [1,9,8,11,3,0,5,7,0,0,2,4] [] Required := by
  refine priced 8 [(1,p 0x1964b4a04a4e4483143988)] ?_
  decide +kernel

theorem step186963 : Forces 13 101 12 [1,9,8,0,3,11,5,7,0,0,2,4] [] Required := by
  refine priced 10006 [(385,p 0xcb26250312718930b49499041882083902),(1153,p 0x194c94a02908)] ?_
  decide +kernel

theorem step186964 : Forces 13 101 12 [1,9,8,0,3,0,5,7,11,0,2,4] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step186965 : Forces 13 101 12 [1,9,8,0,3,0,5,7,0,11,2,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step117239 : Forces 13 101 11 [1,9,8,0,3,0,5,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step186961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186962⟩, True.intro⟩, step186963⟩, True.intro⟩, True.intro⟩, step186964⟩, step186965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63462 : Forces 13 101 10 [1,9,8,0,3,0,5,7,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step117239
  decide +kernel

theorem step63463 : Forces 13 101 10 [1,0,8,9,3,0,5,7,0,0,2,4] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step63464 : Forces 13 101 10 [1,0,8,0,3,9,5,7,0,0,2,4] [] Required := by
  refine collision 4 6 6 8 12 ?_
  decide +kernel

theorem step63465 : Forces 13 101 10 [1,0,8,0,3,0,5,7,9,0,2,4] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c992628f1c83162882),(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step63466 : Forces 13 101 10 [1,0,8,0,3,0,5,7,0,9,2,4] [] Required := by
  refine priced 5002 [(349,p 0xc98940c49c99262911c83162882),(116,p 0x94a478e628b14830e1882),(872,p 0xa1082)] ?_
  decide +kernel

theorem step29815 : Forces 13 101 9 [1,0,8,0,3,0,5,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step63461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63462⟩, True.intro⟩, step63463⟩, True.intro⟩, step63464⟩, True.intro⟩, True.intro⟩, step63465⟩, step63466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29816 : Forces 13 101 9 [1,0,0,8,3,0,5,7,0,0,2,4] [] Required := by
  refine priced 11 [(1,p 0x32c98940b49c89062883107962882)] ?_
  decide +kernel

theorem step29817 : Forces 13 101 9 [1,0,0,0,3,8,5,7,0,0,2,4] [] Required := by
  refine priced 10000 [(833,p 0x1964c4a04a4e25261e5962882),(834,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step29818 : Forces 13 101 9 [1,0,0,0,3,0,5,7,8,0,2,4] [] Required := by
  refine priced 9997 [(833,p 0x326292314818a39324c51e6962882),(834,p 0x631838a1082)] ?_
  decide +kernel

theorem step29819 : Forces 13 101 9 [1,0,0,0,3,0,5,7,0,8,2,4] [] Required := by
  refine priced 10000 [(238,p 0x19312818939324c5226962882),(476,p 0x19312818939120c51e6962882),(715,p 0x12948f18c51638e1882),(238,p 0x12948f18c51638a1082),(476,p 0x38a1082)] ?_
  decide +kernel

theorem step13718 : Forces 13 101 8 [1,0,0,0,3,0,5,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step29813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29814⟩, step29815⟩, step29816⟩, True.intro⟩, step29817⟩, True.intro⟩, True.intro⟩, step29818⟩, step29819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29820 : Forces 13 101 9 [1,0,0,0,3,0,5,0,7,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step117240 : Forces 13 101 11 [1,8,0,0,3,0,5,0,7,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step186966 : Forces 13 101 12 [1,8,10,0,3,0,5,0,7,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step186967 : Forces 13 101 12 [1,8,10,11,3,0,5,0,7,0,2,4] [] Required := by
  refine priced 25 [(1,p 0x32629264b41c99262873103186),(2,p 0x1931492a4a0e4473143988)] ?_
  decide +kernel

theorem step186968 : Forces 13 101 12 [1,8,10,0,3,11,5,0,7,0,2,4] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step186969 : Forces 13 101 12 [1,8,10,0,3,0,5,11,7,0,2,4] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step186970 : Forces 13 101 12 [1,8,10,0,3,0,5,0,7,11,2,4] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step117241 : Forces 13 101 11 [1,8,10,0,3,0,5,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step186966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186967⟩, True.intro⟩, step186968⟩, True.intro⟩, step186969⟩, True.intro⟩, step186970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186971 : Forces 13 101 12 [1,8,0,10,3,0,5,0,7,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step186972 : Forces 13 101 12 [1,8,11,10,3,0,5,0,7,0,2,4] [] Required := by
  refine priced 25 [(1,p 0x32629264b41c99262873103186),(2,p 0x1931492a4a0e4473143988)] ?_
  decide +kernel

theorem step186973 : Forces 13 101 12 [1,8,0,10,3,11,5,0,7,0,2,4] [] Required := by
  refine priced 10002 [(294,p 0xc98a499310712830941442083c618830c2),(196,p 0x64c5249928388418420a2c518828c2),(883,p 0x3262924c941c420c2c318818c2)] ?_
  decide +kernel

theorem step186974 : Forces 13 101 12 [1,8,0,10,3,0,5,11,7,0,2,4] [] Required := by
  refine priced 10003 [(256,p 0xc98a48c520628e4c931441883c518828c2),(257,p 0xc98a48c5205a8e4c8314398834518828c2),(513,p 0x64c5245a9044831439882c518828c2)] ?_
  decide +kernel

theorem step186975 : Forces 13 101 12 [1,8,0,10,3,0,5,0,7,11,2,4] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step117242 : Forces 13 101 11 [1,8,0,10,3,0,5,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step186971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186972⟩, True.intro⟩, True.intro⟩, step186973⟩, True.intro⟩, step186974⟩, True.intro⟩, step186975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186976 : Forces 13 101 12 [1,8,0,0,3,10,5,0,7,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step275256 : Forces 13 101 13 [1,8,11,0,3,10,5,0,7,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step275257 : Forces 13 101 13 [1,8,11,12,3,10,5,0,7,0,2,4] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step275258 : Forces 13 101 13 [1,8,11,0,3,10,5,12,7,0,2,4] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step275259 : Forces 13 101 13 [1,8,11,0,3,10,5,0,7,12,2,4] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step186977 : Forces 13 101 12 [1,8,11,0,3,10,5,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step275256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275257⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275258⟩, True.intro⟩, step275259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186978 : Forces 13 101 12 [1,8,0,11,3,10,5,0,7,0,2,4] [] Required := by
  refine priced 10002 [(294,p 0xc98a499310712830941442083c618830c2),(196,p 0x64c5249928388418420a2c518828c2),(883,p 0x3262924c941c420c2c318818c2)] ?_
  decide +kernel

theorem step186979 : Forces 13 101 12 [1,8,0,0,3,10,5,11,7,0,2,4] [] Required := by
  refine collision 4 7 7 9 18 ?_
  decide +kernel

theorem step186980 : Forces 13 101 12 [1,8,0,0,3,10,5,0,7,11,2,4] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step117243 : Forces 13 101 11 [1,8,0,0,3,10,5,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step186976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186977⟩, step186978⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186979⟩, True.intro⟩, step186980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117244 : Forces 13 101 11 [1,8,0,0,3,0,5,10,7,0,2,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992629134518828c2)] ?_
  decide +kernel

theorem step117245 : Forces 13 101 11 [1,8,0,0,3,0,5,0,7,10,2,4] [] Required := by
  refine priced 10000 [(476,p 0x64b41c990628f2c518828c2),(1429,p 0x4c841c78e628b24318818c2)] ?_
  decide +kernel

theorem step63467 : Forces 13 101 10 [1,8,0,0,3,0,5,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step117240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117241⟩, step117242⟩, True.intro⟩, step117243⟩, True.intro⟩, step117244⟩, True.intro⟩, step117245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29821 : Forces 13 101 9 [1,8,0,0,3,0,5,0,7,0,2,4] [] Required := by
  refine advance 0 2 ?_ step63467
  decide +kernel

theorem step63468 : Forces 13 101 10 [1,0,8,0,3,0,5,0,7,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step186981 : Forces 13 101 12 [1,9,8,0,3,0,5,0,7,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step186982 : Forces 13 101 12 [1,9,8,11,3,0,5,0,7,0,2,4] [] Required := by
  refine priced 25 [(1,p 0x32629264b41c99262873103186),(2,p 0x1931492a4a0e4473143988)] ?_
  decide +kernel

theorem step275260 : Forces 13 101 13 [1,9,8,0,3,11,5,0,7,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step275261 : Forces 13 101 13 [1,9,8,12,3,11,5,0,7,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step275262 : Forces 13 101 13 [1,9,8,0,3,11,5,12,7,0,2,4] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step275263 : Forces 13 101 13 [1,9,8,0,3,11,5,0,7,12,2,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step186983 : Forces 13 101 12 [1,9,8,0,3,11,5,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step275260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275261⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275262⟩, True.intro⟩, step275263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186984 : Forces 13 101 12 [1,9,8,0,3,0,5,11,7,0,2,4] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step186985 : Forces 13 101 12 [1,9,8,0,3,0,5,0,7,11,2,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step117246 : Forces 13 101 11 [1,9,8,0,3,0,5,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step186981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186982⟩, True.intro⟩, step186983⟩, True.intro⟩, step186984⟩, True.intro⟩, step186985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63469 : Forces 13 101 10 [1,9,8,0,3,0,5,0,7,0,2,4] [] Required := by
  refine advance 0 2 ?_ step117246
  decide +kernel

theorem step63470 : Forces 13 101 10 [1,0,8,9,3,0,5,0,7,0,2,4] [] Required := by
  refine priced 10000 [(667,p 0xc98a499250726418a1cc4162882),(666,p 0xc98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step63471 : Forces 13 101 10 [1,0,8,0,3,9,5,0,7,0,2,4] [] Required := by
  refine priced 10001 [(357,p 0x193149325a0e250612828f1c831a3082),(714,p 0x193149264a0e210610828d14830e1882),(358,p 0x64b524990838b14830e1882),(1071,p 0xa1082)] ?_
  decide +kernel

theorem step63472 : Forces 13 101 10 [1,0,8,0,3,0,5,9,7,0,2,4] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c992628f1c83162882),(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step63473 : Forces 13 101 10 [1,0,8,0,3,0,5,0,7,9,2,4] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step29822 : Forces 13 101 9 [1,0,8,0,3,0,5,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step63468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63469⟩, True.intro⟩, step63470⟩, True.intro⟩, step63471⟩, True.intro⟩, step63472⟩, True.intro⟩, step63473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29823 : Forces 13 101 9 [1,0,0,8,3,0,5,0,7,0,2,4] [] Required := by
  refine priced 10001 [(725,p 0x32629264a41c99062873106962882),(145,p 0x32629254941c88e62873105962882),(289,p 0x3262924c941c78e628731058e1882)] ?_
  decide +kernel

theorem step29824 : Forces 13 101 9 [1,0,0,0,3,8,5,0,7,0,2,4] [] Required := by
  refine priced 16 [(1,p 0x32629264a41c4a0c25051e7962882),(1,p 0xc98a49325071a48e1882),(1,p 0x38a1082)] ?_
  decide +kernel

theorem step29825 : Forces 13 101 9 [1,0,0,0,3,0,5,8,7,0,2,4] [] Required := by
  refine priced 9997 [(833,p 0x326292314818a39324c51e6962882),(834,p 0x631838a1082)] ?_
  decide +kernel

theorem step29826 : Forces 13 101 9 [1,0,0,0,3,0,5,0,7,8,2,4] [] Required := by
  refine priced 10001 [(370,p 0xc96839320c51e7962882),(93,p 0xc9483931cc51e7962882),(93,p 0x990838f1cc51e58e1882),(1388,p 0x990838f18c51638e1882),(93,p 0x12840f18c51638e1882)] ?_
  decide +kernel

theorem step13719 : Forces 13 101 8 [1,0,0,0,3,0,5,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step29820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29821⟩, step29822⟩, step29823⟩, True.intro⟩, step29824⟩, True.intro⟩, step29825⟩, True.intro⟩, step29826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29827 : Forces 13 101 9 [1,0,0,0,3,0,5,0,0,7,2,4] [8] Required := by
  refine priced 18 [(1,p 0x32c92839320c51e5962882),(1,p 0x3299283911cc51a4922082),(1,p 0x26990838f18c51638e1882)] ?_
  decide +kernel

theorem step29828 : Forces 13 101 9 [1,8,0,0,3,0,5,0,0,7,2,4] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step29829 : Forces 13 101 9 [1,0,8,0,3,0,5,0,0,7,2,4] [] Required := by
  refine priced 9998 [(339,p 0x1964c41c990628f1883162882),(169,p 0x1964b41c890628f1883162882),(763,p 0x174c841c78e628b14830e1882),(678,p 0x4d121071e318a14840e1882),(85,p 0x21080a1082)] ?_
  decide +kernel

theorem step29830 : Forces 13 101 9 [1,0,0,8,3,0,5,0,0,7,2,4] [] Required := by
  refine priced 10003 [(288,p 0x1964b41c89062873106962882),(385,p 0x195c941c89062873106962882),(289,p 0x195c941c89062873105962882),(96,p 0x194c841c78e628631058e1882),(192,p 0x9a2420e34631438a1082),(769,p 0x26421018c60a1082)] ?_
  decide +kernel

theorem step29831 : Forces 13 101 9 [1,0,0,0,3,8,5,0,0,7,2,4] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step29832 : Forces 13 101 9 [1,0,0,0,3,0,5,8,0,7,2,4] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step29833 : Forces 13 101 9 [1,0,0,0,3,0,5,0,8,7,2,4] [] Required := by
  refine priced 10001 [(370,p 0xc96839320c51e7962882),(93,p 0xc9483931cc51e7962882),(93,p 0x990838f1cc51e58e1882),(1388,p 0x990838f18c51638e1882),(93,p 0x12840f18c51638e1882)] ?_
  decide +kernel

theorem step13720 : Forces 13 101 8 [1,0,0,0,3,0,5,0,0,7,2,4] [] Required := by
  refine splitGap ?_ step29827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29828⟩, step29829⟩, step29830⟩, True.intro⟩, step29831⟩, True.intro⟩, step29832⟩, step29833⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13721 : Forces 13 101 8 [1,0,0,0,3,0,0,5,0,0,2,4] [7] Required := by
  refine priced 18 [(1,p 0xcb262504d320c51e5962882),(1,p 0xcb24a504d11cc51a4922082),(1,p 0xca64a5044f18c51638e1882)] ?_
  decide +kernel

theorem step63474 : Forces 13 101 10 [1,7,0,0,3,0,0,5,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step117247 : Forces 13 101 11 [1,7,9,0,3,0,0,5,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step117248 : Forces 13 101 11 [1,7,9,10,3,0,0,5,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step186986 : Forces 13 101 12 [1,7,9,0,3,10,0,5,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step186987 : Forces 13 101 12 [1,7,9,11,3,10,0,5,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step186988 : Forces 13 101 12 [1,7,9,0,3,10,11,5,0,0,2,4] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step186989 : Forces 13 101 12 [1,7,9,0,3,10,0,5,11,0,2,4] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step186990 : Forces 13 101 12 [1,7,9,0,3,10,0,5,0,11,2,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step117249 : Forces 13 101 11 [1,7,9,0,3,10,0,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step186986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186987⟩, True.intro⟩, True.intro⟩, step186988⟩, True.intro⟩, step186989⟩, step186990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186991 : Forces 13 101 12 [1,7,9,0,3,0,10,5,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step186992 : Forces 13 101 12 [1,7,9,11,3,0,10,5,0,0,2,4] [] Required := by
  refine priced 8 [(1,p 0x1964b4a04a4e4483143988)] ?_
  decide +kernel

theorem step275264 : Forces 13 101 13 [1,7,9,0,3,11,10,5,0,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step275265 : Forces 13 101 13 [1,7,9,12,3,11,10,5,0,0,2,4] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step275266 : Forces 13 101 13 [1,7,9,0,3,11,10,5,12,0,2,4] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step275267 : Forces 13 101 13 [1,7,9,0,3,11,10,5,0,12,2,4] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step186993 : Forces 13 101 12 [1,7,9,0,3,11,10,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step275264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275266⟩, step275267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186994 : Forces 13 101 12 [1,7,9,0,3,0,10,5,11,0,2,4] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step186995 : Forces 13 101 12 [1,7,9,0,3,0,10,5,0,11,2,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step117250 : Forces 13 101 11 [1,7,9,0,3,0,10,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step186991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186992⟩, True.intro⟩, step186993⟩, True.intro⟩, True.intro⟩, step186994⟩, step186995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186996 : Forces 13 101 12 [1,7,9,0,3,0,0,5,10,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step186997 : Forces 13 101 12 [1,7,9,11,3,0,0,5,10,0,2,4] [] Required := by
  refine priced 9999 [(667,p 0x19314918a4134c83143988),(666,p 0xc98a4934473143188)] ?_
  decide +kernel

theorem step275268 : Forces 13 101 13 [1,7,9,0,3,11,0,5,10,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step275269 : Forces 13 101 13 [1,7,9,12,3,11,0,5,10,0,2,4] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step275270 : Forces 13 101 13 [1,7,9,0,3,11,12,5,10,0,2,4] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step275271 : Forces 13 101 13 [1,7,9,0,3,11,0,5,10,12,2,4] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step186998 : Forces 13 101 12 [1,7,9,0,3,11,0,5,10,0,2,4] [] Required := by
  refine splitGap ?_ step275268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275269⟩, True.intro⟩, True.intro⟩, step275270⟩, True.intro⟩, True.intro⟩, step275271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186999 : Forces 13 101 12 [1,7,9,0,3,0,11,5,10,0,2,4] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step187000 : Forces 13 101 12 [1,7,9,0,3,0,0,5,10,11,2,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step117251 : Forces 13 101 11 [1,7,9,0,3,0,0,5,10,0,2,4] [] Required := by
  refine splitGap ?_ step186996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186997⟩, True.intro⟩, step186998⟩, step186999⟩, True.intro⟩, True.intro⟩, step187000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117252 : Forces 13 101 11 [1,7,9,0,3,0,0,5,0,10,2,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step63475 : Forces 13 101 10 [1,7,9,0,3,0,0,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step117247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step117248⟩, True.intro⟩, step117249⟩, step117250⟩, True.intro⟩, step117251⟩, step117252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63476 : Forces 13 101 10 [1,7,0,9,3,0,0,5,0,0,2,4] [] Required := by
  refine priced 50 [(1,p 0x32c9894174c9314418834518828c2),(4,p 0x32c989413448314398834518828c2),(1,p 0x6494a489a318a)] ?_
  decide +kernel

theorem step117253 : Forces 13 101 11 [1,7,0,0,3,9,0,5,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step187001 : Forces 13 101 12 [1,7,10,0,3,9,0,5,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step187002 : Forces 13 101 12 [1,7,10,11,3,9,0,5,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step361099 : Forces 13 101 14 [1,7,10,0,3,9,11,5,0,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step361100 : Forces 13 101 14 [1,7,10,13,3,9,11,5,0,0,2,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step361101 : Forces 13 101 14 [1,7,10,0,3,9,11,5,13,0,2,4] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step361102 : Forces 13 101 14 [1,7,10,0,3,9,11,5,0,13,2,4] [] Required := by
  refine priced 2 [(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step275272 : Forces 13 101 13 [1,7,10,0,3,9,11,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step361099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361100⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361101⟩, step361102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187003 : Forces 13 101 12 [1,7,10,0,3,9,11,5,0,0,2,4] [] Required := by
  refine advance 4 6 ?_ step275272
  decide +kernel

theorem step361103 : Forces 13 101 14 [1,7,10,0,3,9,0,5,11,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step361104 : Forces 13 101 14 [1,7,10,13,3,9,0,5,11,0,2,4] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step361105 : Forces 13 101 14 [1,7,10,0,3,9,13,5,11,0,2,4] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step409971 : Forces 13 101 15 [1,7,10,0,3,9,0,5,11,13,2,4] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step409972 : Forces 13 101 15 [1,7,10,14,3,9,0,5,11,13,2,4] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step409973 : Forces 13 101 15 [1,7,10,0,3,9,14,5,11,13,2,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step361106 : Forces 13 101 14 [1,7,10,0,3,9,0,5,11,13,2,4] [] Required := by
  refine splitGap ?_ step409971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409972⟩, True.intro⟩, True.intro⟩, step409973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275273 : Forces 13 101 13 [1,7,10,0,3,9,0,5,11,0,2,4] [] Required := by
  refine splitGap ?_ step361103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361104⟩, True.intro⟩, True.intro⟩, step361105⟩, True.intro⟩, True.intro⟩, step361106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187004 : Forces 13 101 12 [1,7,10,0,3,9,0,5,11,0,2,4] [] Required := by
  refine advance 4 6 ?_ step275273
  decide +kernel

theorem step187005 : Forces 13 101 12 [1,7,10,0,3,9,0,5,0,11,2,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step117254 : Forces 13 101 11 [1,7,10,0,3,9,0,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step187001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187002⟩, True.intro⟩, True.intro⟩, step187003⟩, True.intro⟩, step187004⟩, step187005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117255 : Forces 13 101 11 [1,7,0,10,3,9,0,5,0,0,2,4] [] Required := by
  refine priced 10000 [(333,p 0x1964c4a0b92730839441c834518828c2),(667,p 0x1964c4a0990730839441c834518828c2)] ?_
  decide +kernel

theorem step117256 : Forces 13 101 11 [1,7,0,0,3,9,10,5,0,0,2,4] [] Required := by
  refine priced 9997 [(120,p 0x1964c4a05a4e25261292913c618830c2),(362,p 0x1964c4a05a4e252612929134518828c2),(120,p 0x1964c4a04a4e252612929134518828c2),(1205,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step187006 : Forces 13 101 12 [1,7,0,0,3,9,0,5,10,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step361107 : Forces 13 101 14 [1,7,11,0,3,9,0,5,10,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step361108 : Forces 13 101 14 [1,7,11,13,3,9,0,5,10,0,2,4] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step361109 : Forces 13 101 14 [1,7,11,0,3,9,13,5,10,0,2,4] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step361110 : Forces 13 101 14 [1,7,11,0,3,9,0,5,10,13,2,4] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step275274 : Forces 13 101 13 [1,7,11,0,3,9,0,5,10,0,2,4] [] Required := by
  refine splitGap ?_ step361107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361108⟩, True.intro⟩, True.intro⟩, step361109⟩, True.intro⟩, True.intro⟩, step361110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187007 : Forces 13 101 12 [1,7,11,0,3,9,0,5,10,0,2,4] [] Required := by
  refine advance 4 6 ?_ step275274
  decide +kernel

theorem step187008 : Forces 13 101 12 [1,7,0,11,3,9,0,5,10,0,2,4] [] Required := by
  refine priced 9997 [(625,p 0xc98a48c520b92730939441c834618830c2),(208,p 0xc98a48c520992730839439c834618830c2),(1250,p 0x5294)] ?_
  decide +kernel

theorem step187009 : Forces 13 101 12 [1,7,0,0,3,9,11,5,10,0,2,4] [] Required := by
  refine priced 20 [(1,p 0x326292314816a38f2c518828c2),(1,p 0x19314918a40f2c518828c2)] ?_
  decide +kernel

theorem step187010 : Forces 13 101 12 [1,7,0,0,3,9,0,5,10,11,2,4] [] Required := by
  refine priced 7 [(1,p 0x1320e610728d2c418820c2)] ?_
  decide +kernel

theorem step117257 : Forces 13 101 11 [1,7,0,0,3,9,0,5,10,0,2,4] [] Required := by
  refine splitGap ?_ step187006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187007⟩, step187008⟩, True.intro⟩, True.intro⟩, step187009⟩, True.intro⟩, True.intro⟩, step187010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117258 : Forces 13 101 11 [1,7,0,0,3,9,0,5,0,10,2,4] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step63477 : Forces 13 101 10 [1,7,0,0,3,9,0,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step117253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117254⟩, step117255⟩, True.intro⟩, True.intro⟩, step117256⟩, True.intro⟩, step117257⟩, step117258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117259 : Forces 13 101 11 [1,7,0,0,3,0,9,5,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step187011 : Forces 13 101 12 [1,7,10,0,3,0,9,5,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step187012 : Forces 13 101 12 [1,7,10,11,3,0,9,5,0,0,2,4] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step187013 : Forces 13 101 12 [1,7,10,0,3,11,9,5,0,0,2,4] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step187014 : Forces 13 101 12 [1,7,10,0,3,0,9,5,11,0,2,4] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e4c931478c41852082902)] ?_
  decide +kernel

theorem step187015 : Forces 13 101 12 [1,7,10,0,3,0,9,5,0,11,2,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step117260 : Forces 13 101 11 [1,7,10,0,3,0,9,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step187011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187012⟩, True.intro⟩, step187013⟩, True.intro⟩, True.intro⟩, step187014⟩, step187015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117261 : Forces 13 101 11 [1,7,0,10,3,0,9,5,0,0,2,4] [] Required := by
  refine priced 20 [(1,p 0x1964c4a05a4e448314418834518828c2),(1,p 0x1964c4a04a4e448314418834518828c2)] ?_
  decide +kernel

theorem step117262 : Forces 13 101 11 [1,7,0,0,3,10,9,5,0,0,2,4] [] Required := by
  refine priced 9997 [(120,p 0x1964c4a05a4e25261292913c618830c2),(362,p 0x1964c4a05a4e252612929134518828c2),(120,p 0x1964c4a04a4e252612929134518828c2),(1205,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step117263 : Forces 13 101 11 [1,7,0,0,3,0,9,5,10,0,2,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992629134518828c2)] ?_
  decide +kernel

theorem step187016 : Forces 13 101 12 [1,7,0,0,3,0,9,5,0,10,2,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step187017 : Forces 13 101 12 [1,7,11,0,3,0,9,5,0,10,2,4] [] Required := by
  refine priced 2 [(1,p 0x264a503463142908)] ?_
  decide +kernel

theorem step187018 : Forces 13 101 12 [1,7,0,11,3,0,9,5,0,10,2,4] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step187019 : Forces 13 101 12 [1,7,0,0,3,11,9,5,0,10,2,4] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step187020 : Forces 13 101 12 [1,7,0,0,3,0,9,5,11,10,2,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step117264 : Forces 13 101 11 [1,7,0,0,3,0,9,5,0,10,2,4] [] Required := by
  refine splitGap ?_ step187016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187017⟩, step187018⟩, True.intro⟩, step187019⟩, True.intro⟩, True.intro⟩, step187020⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63478 : Forces 13 101 10 [1,7,0,0,3,0,9,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step117259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117260⟩, step117261⟩, True.intro⟩, step117262⟩, True.intro⟩, True.intro⟩, step117263⟩, step117264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63479 : Forces 13 101 10 [1,7,0,0,3,0,0,5,9,0,2,4] [] Required := by
  refine priced 9 [(1,p 0x326292314826992628d2c518828c2)] ?_
  decide +kernel

theorem step117265 : Forces 13 101 11 [1,7,0,0,3,0,0,5,0,9,2,4] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step117266 : Forces 13 101 11 [1,7,10,0,3,0,0,5,0,9,2,4] [] Required := by
  refine priced 2 [(1,p 0x99294113463142908)] ?_
  decide +kernel

theorem step117267 : Forces 13 101 11 [1,7,0,10,3,0,0,5,0,9,2,4] [] Required := by
  refine priced 9996 [(345,p 0xc989417448314418834518828c2),(345,p 0xc989413448314418834518828c2),(344,p 0xc98941344831441882c518828c2)] ?_
  decide +kernel

theorem step275275 : Forces 13 101 13 [1,7,0,0,3,10,0,5,0,9,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step275276 : Forces 13 101 13 [1,7,12,0,3,10,0,5,0,9,2,4] [] Required := by
  refine priced 2 [(1,p 0x992940839c2908)] ?_
  decide +kernel

theorem step275277 : Forces 13 101 13 [1,7,0,12,3,10,0,5,0,9,2,4] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step275278 : Forces 13 101 13 [1,7,0,0,3,10,12,5,0,9,2,4] [] Required := by
  refine priced 1 [(1,p 0x25291218c6)] ?_
  decide +kernel

theorem step275279 : Forces 13 101 13 [1,7,0,0,3,10,0,5,12,9,2,4] [] Required := by
  refine priced 10002 [(476,p 0x1324e610728f34518828c2),(953,p 0x1120e610728d2c318818c2),(476,p 0x18c6)] ?_
  decide +kernel

theorem step187021 : Forces 13 101 12 [1,7,0,0,3,10,0,5,0,9,2,4] [] Required := by
  refine splitGap ?_ step275275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275276⟩, step275277⟩, True.intro⟩, True.intro⟩, step275278⟩, True.intro⟩, step275279⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117268 : Forces 13 101 11 [1,7,0,0,3,10,0,5,0,9,2,4] [] Required := by
  refine advance 9 11 ?_ step187021
  decide +kernel

theorem step117269 : Forces 13 101 11 [1,7,0,0,3,0,10,5,0,9,2,4] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step117270 : Forces 13 101 11 [1,7,0,0,3,0,0,5,10,9,2,4] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step63480 : Forces 13 101 10 [1,7,0,0,3,0,0,5,0,9,2,4] [] Required := by
  refine splitGap ?_ step117265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117266⟩, step117267⟩, True.intro⟩, step117268⟩, step117269⟩, True.intro⟩, step117270⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29834 : Forces 13 101 9 [1,7,0,0,3,0,0,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step63474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63475⟩, step63476⟩, True.intro⟩, step63477⟩, step63478⟩, True.intro⟩, step63479⟩, step63480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13722 : Forces 13 101 8 [1,7,0,0,3,0,0,5,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step29834
  decide +kernel

end Pure13L101
