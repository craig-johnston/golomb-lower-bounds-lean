import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step111062 : Forces 13 101 11 [1,5,0,0,8,9,2,0,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step111063 : Forces 13 101 11 [1,5,10,0,8,9,2,0,0,0,3,4] [] Required := by
  refine priced 8 [(2,p 0x194d12107162106),(1,p 0x5d344841c2108),(1,p 0x1344841c2108)] ?_
  decide +kernel

theorem step266204 : Forces 13 101 13 [1,5,0,10,8,9,2,0,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step266205 : Forces 13 101 13 [1,5,12,10,8,9,2,0,0,0,3,4] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step266206 : Forces 13 101 13 [1,5,0,10,8,9,2,12,0,0,3,4] [] Required := by
  refine priced 8 [(1,p 0x32c92940949c4a4c2c418820c2),(1,p 0x5c94a418c6)] ?_
  decide +kernel

theorem step355959 : Forces 13 101 14 [1,5,0,10,8,9,2,0,12,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step355960 : Forces 13 101 14 [1,5,13,10,8,9,2,0,12,0,3,4] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step355961 : Forces 13 101 14 [1,5,0,10,8,9,2,13,12,0,3,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step407382 : Forces 13 101 15 [1,5,0,10,8,9,2,0,12,13,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step407383 : Forces 13 101 15 [1,5,14,10,8,9,2,0,12,13,3,4] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step407384 : Forces 13 101 15 [1,5,0,10,8,9,2,14,12,13,3,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step355962 : Forces 13 101 14 [1,5,0,10,8,9,2,0,12,13,3,4] [] Required := by
  refine splitGap ?_ step407382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407383⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407384⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266207 : Forces 13 101 13 [1,5,0,10,8,9,2,0,12,0,3,4] [] Required := by
  refine splitGap ?_ step355959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355960⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355961⟩, True.intro⟩, step355962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266208 : Forces 13 101 13 [1,5,0,10,8,9,2,0,0,12,3,4] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step178307 : Forces 13 101 12 [1,5,0,10,8,9,2,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step266204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266206⟩, step266207⟩, step266208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111064 : Forces 13 101 11 [1,5,0,10,8,9,2,0,0,0,3,4] [] Required := by
  refine advance 5 7 ?_ step178307
  decide +kernel

theorem step111065 : Forces 13 101 11 [1,5,0,0,8,9,2,10,0,0,3,4] [] Required := by
  refine priced 10006 [(139,p 0x1964c4a0624e312616929344718838c2),(139,p 0x1964c4a0624e2d2612929344718838c2),(139,p 0x1964c4a0624e2d261292933c618830c2),(1250,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step266209 : Forces 13 101 13 [1,5,0,0,8,9,2,0,10,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step266210 : Forces 13 101 13 [1,5,12,0,8,9,2,0,10,0,3,4] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step355963 : Forces 13 101 14 [1,5,0,12,8,9,2,0,10,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step355964 : Forces 13 101 14 [1,5,13,12,8,9,2,0,10,0,3,4] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step355965 : Forces 13 101 14 [1,5,0,12,8,9,2,13,10,0,3,4] [] Required := by
  refine priced 10005 [(333,p 0x326292314818a38c518528a3c718838c2),(334,p 0x19314918a40c51c5a8c3c718838c2)] ?_
  decide +kernel

theorem step355966 : Forces 13 101 14 [1,5,0,12,8,9,2,0,10,13,3,4] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step266211 : Forces 13 101 13 [1,5,0,12,8,9,2,0,10,0,3,4] [] Required := by
  refine splitGap ?_ step355963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355965⟩, True.intro⟩, step355966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266212 : Forces 13 101 13 [1,5,0,0,8,9,2,12,10,0,3,4] [] Required := by
  refine priced 10006 [(417,p 0x64c5246290314718a3133c718838c2),(1250,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step266213 : Forces 13 101 13 [1,5,0,0,8,9,2,0,10,12,3,4] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step178308 : Forces 13 101 12 [1,5,0,0,8,9,2,0,10,0,3,4] [] Required := by
  refine splitGap ?_ step266209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266210⟩, step266211⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266212⟩, True.intro⟩, step266213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111066 : Forces 13 101 11 [1,5,0,0,8,9,2,0,10,0,3,4] [] Required := by
  refine advance 5 7 ?_ step178308
  decide +kernel

theorem step111067 : Forces 13 101 11 [1,5,0,0,8,9,2,0,0,10,3,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step58672 : Forces 13 101 10 [1,5,0,0,8,9,2,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step111062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111063⟩, step111064⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111065⟩, step111066⟩, step111067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111068 : Forces 13 101 11 [1,5,0,0,8,0,2,9,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step266214 : Forces 13 101 13 [1,5,10,0,8,0,2,9,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step355967 : Forces 13 101 14 [1,5,10,12,8,0,2,9,0,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step355968 : Forces 13 101 14 [1,5,10,12,8,13,2,9,0,0,3,4] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step355969 : Forces 13 101 14 [1,5,10,12,8,0,2,9,13,0,3,4] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step355970 : Forces 13 101 14 [1,5,10,12,8,0,2,9,0,13,3,4] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step266215 : Forces 13 101 13 [1,5,10,12,8,0,2,9,0,0,3,4] [] Required := by
  refine splitGap ?_ step355967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355968⟩, True.intro⟩, True.intro⟩, step355969⟩, step355970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266216 : Forces 13 101 13 [1,5,10,0,8,12,2,9,0,0,3,4] [] Required := by
  refine priced 5 [(1,p 0xca64a502527162106),(1,p 0x174c94a02908)] ?_
  decide +kernel

theorem step355971 : Forces 13 101 14 [1,5,10,0,8,0,2,9,12,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step355972 : Forces 13 101 14 [1,5,10,13,8,0,2,9,12,0,3,4] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step355973 : Forces 13 101 14 [1,5,10,0,8,13,2,9,12,0,3,4] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step355974 : Forces 13 101 14 [1,5,10,0,8,0,2,9,12,13,3,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step266217 : Forces 13 101 13 [1,5,10,0,8,0,2,9,12,0,3,4] [] Required := by
  refine splitGap ?_ step355971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step355972⟩, True.intro⟩, step355973⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266218 : Forces 13 101 13 [1,5,10,0,8,0,2,9,0,12,3,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step178309 : Forces 13 101 12 [1,5,10,0,8,0,2,9,0,0,3,4] [] Required := by
  refine splitGap ?_ step266214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step266215⟩, True.intro⟩, step266216⟩, True.intro⟩, True.intro⟩, step266217⟩, step266218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111069 : Forces 13 101 11 [1,5,10,0,8,0,2,9,0,0,3,4] [] Required := by
  refine advance 6 8 ?_ step178309
  decide +kernel

theorem step266219 : Forces 13 101 13 [1,5,0,10,8,0,2,9,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step266220 : Forces 13 101 13 [1,5,12,10,8,0,2,9,0,0,3,4] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step355975 : Forces 13 101 14 [1,5,0,10,8,12,2,9,0,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step355976 : Forces 13 101 14 [1,5,13,10,8,12,2,9,0,0,3,4] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step355977 : Forces 13 101 14 [1,5,0,10,8,12,2,9,13,0,3,4] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step355978 : Forces 13 101 14 [1,5,0,10,8,12,2,9,0,13,3,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step266221 : Forces 13 101 13 [1,5,0,10,8,12,2,9,0,0,3,4] [] Required := by
  refine splitGap ?_ step355975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355977⟩, step355978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355979 : Forces 13 101 14 [1,5,0,10,8,0,2,9,12,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step355980 : Forces 13 101 14 [1,5,13,10,8,0,2,9,12,0,3,4] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step355981 : Forces 13 101 14 [1,5,0,10,8,13,2,9,12,0,3,4] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step355982 : Forces 13 101 14 [1,5,0,10,8,0,2,9,12,13,3,4] [] Required := by
  refine priced 84 [(3,p 0x4c9314418834518828c2),(6,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step266222 : Forces 13 101 13 [1,5,0,10,8,0,2,9,12,0,3,4] [] Required := by
  refine splitGap ?_ step355979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355980⟩, True.intro⟩, True.intro⟩, step355981⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355983 : Forces 13 101 14 [1,5,0,10,8,0,2,9,0,12,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step355984 : Forces 13 101 14 [1,5,13,10,8,0,2,9,0,12,3,4] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step355985 : Forces 13 101 14 [1,5,0,10,8,13,2,9,0,12,3,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step355986 : Forces 13 101 14 [1,5,0,10,8,0,2,9,13,12,3,4] [] Required := by
  refine priced 84 [(3,p 0x4c9314418834518828c2),(6,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step266223 : Forces 13 101 13 [1,5,0,10,8,0,2,9,0,12,3,4] [] Required := by
  refine splitGap ?_ step355983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355984⟩, True.intro⟩, True.intro⟩, step355985⟩, True.intro⟩, True.intro⟩, step355986⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178310 : Forces 13 101 12 [1,5,0,10,8,0,2,9,0,0,3,4] [] Required := by
  refine splitGap ?_ step266219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266220⟩, True.intro⟩, True.intro⟩, step266221⟩, True.intro⟩, True.intro⟩, step266222⟩, step266223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111070 : Forces 13 101 11 [1,5,0,10,8,0,2,9,0,0,3,4] [] Required := by
  refine advance 6 8 ?_ step178310
  decide +kernel

theorem step111071 : Forces 13 101 11 [1,5,0,0,8,10,2,9,0,0,3,4] [] Required := by
  refine priced 10006 [(139,p 0x1964c4a0624e312616929344718838c2),(139,p 0x1964c4a0624e2d2612929344718838c2),(139,p 0x1964c4a0624e2d261292933c618830c2),(1250,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step266224 : Forces 13 101 13 [1,5,0,0,8,0,2,9,10,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step355987 : Forces 13 101 14 [1,5,12,0,8,0,2,9,10,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step355988 : Forces 13 101 14 [1,5,12,13,8,0,2,9,10,0,3,4] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step355989 : Forces 13 101 14 [1,5,12,0,8,13,2,9,10,0,3,4] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step355990 : Forces 13 101 14 [1,5,12,0,8,0,2,9,10,13,3,4] [] Required := by
  refine priced 9996 [(76,p 0x54a31499041882084102),(687,p 0x4c931478a41852082902),(153,p 0x4c831478a41852082902)] ?_
  decide +kernel

theorem step266225 : Forces 13 101 13 [1,5,12,0,8,0,2,9,10,0,3,4] [] Required := by
  refine splitGap ?_ step355987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step355988⟩, True.intro⟩, step355989⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355991 : Forces 13 101 14 [1,5,0,12,8,0,2,9,10,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step355992 : Forces 13 101 14 [1,5,13,12,8,0,2,9,10,0,3,4] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step355993 : Forces 13 101 14 [1,5,0,12,8,13,2,9,10,0,3,4] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step355994 : Forces 13 101 14 [1,5,0,12,8,0,2,9,10,13,3,4] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step266226 : Forces 13 101 13 [1,5,0,12,8,0,2,9,10,0,3,4] [] Required := by
  refine splitGap ?_ step355991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355992⟩, True.intro⟩, True.intro⟩, step355993⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266227 : Forces 13 101 13 [1,5,0,0,8,12,2,9,10,0,3,4] [] Required := by
  refine priced 10005 [(556,p 0x326292314818a39134518828c2),(1111,p 0x18a50b1c318818c2),(1111,p 0x1218c6)] ?_
  decide +kernel

theorem step266228 : Forces 13 101 13 [1,5,0,0,8,0,2,9,10,12,3,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step178311 : Forces 13 101 12 [1,5,0,0,8,0,2,9,10,0,3,4] [] Required := by
  refine splitGap ?_ step266224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266225⟩, step266226⟩, True.intro⟩, step266227⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111072 : Forces 13 101 11 [1,5,0,0,8,0,2,9,10,0,3,4] [] Required := by
  refine advance 6 8 ?_ step178311
  decide +kernel

theorem step266229 : Forces 13 101 13 [1,5,0,0,8,0,2,9,0,10,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step266230 : Forces 13 101 13 [1,5,12,0,8,0,2,9,0,10,3,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step407385 : Forces 13 101 15 [1,5,0,12,8,0,2,9,0,10,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step407386 : Forces 13 101 15 [1,5,14,12,8,0,2,9,0,10,3,4] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step407387 : Forces 13 101 15 [1,5,0,12,8,14,2,9,0,10,3,4] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step407388 : Forces 13 101 15 [1,5,0,12,8,0,2,9,14,10,3,4] [] Required := by
  refine priced 100 [(1,p 0x4c831441883c718828c2),(8,p 0x4c831439882c518828c2),(1,p 0x44831439882c518828c2),(1,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step355995 : Forces 13 101 14 [1,5,0,12,8,0,2,9,0,10,3,4] [] Required := by
  refine splitGap ?_ step407385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407386⟩, True.intro⟩, True.intro⟩, step407387⟩, True.intro⟩, True.intro⟩, step407388⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266231 : Forces 13 101 13 [1,5,0,12,8,0,2,9,0,10,3,4] [] Required := by
  refine advance 9 11 ?_ step355995
  decide +kernel

theorem step266232 : Forces 13 101 13 [1,5,0,0,8,12,2,9,0,10,3,4] [] Required := by
  refine priced 10000 [(1667,p 0x15252812938b1c318818c2),(1666,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step266233 : Forces 13 101 13 [1,5,0,0,8,0,2,9,12,10,3,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step178312 : Forces 13 101 12 [1,5,0,0,8,0,2,9,0,10,3,4] [] Required := by
  refine splitGap ?_ step266229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266230⟩, step266231⟩, True.intro⟩, step266232⟩, True.intro⟩, True.intro⟩, step266233⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111073 : Forces 13 101 11 [1,5,0,0,8,0,2,9,0,10,3,4] [] Required := by
  refine advance 6 8 ?_ step178312
  decide +kernel

theorem step58673 : Forces 13 101 10 [1,5,0,0,8,0,2,9,0,0,3,4] [] Required := by
  refine splitGap ?_ step111068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111069⟩, step111070⟩, True.intro⟩, step111071⟩, True.intro⟩, True.intro⟩, step111072⟩, step111073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111074 : Forces 13 101 11 [1,5,0,0,8,0,2,0,9,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step178313 : Forces 13 101 12 [1,5,10,0,8,0,2,0,9,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step266234 : Forces 13 101 13 [1,5,10,11,8,0,2,0,9,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step266235 : Forces 13 101 13 [1,5,10,11,8,12,2,0,9,0,3,4] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step266236 : Forces 13 101 13 [1,5,10,11,8,0,2,12,9,0,3,4] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step266237 : Forces 13 101 13 [1,5,10,11,8,0,2,0,9,12,3,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step178314 : Forces 13 101 12 [1,5,10,11,8,0,2,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step266234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266235⟩, True.intro⟩, step266236⟩, True.intro⟩, step266237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266238 : Forces 13 101 13 [1,5,10,0,8,11,2,0,9,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step266239 : Forces 13 101 13 [1,5,10,12,8,11,2,0,9,0,3,4] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step266240 : Forces 13 101 13 [1,5,10,0,8,11,2,12,9,0,3,4] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step266241 : Forces 13 101 13 [1,5,10,0,8,11,2,0,9,12,3,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step178315 : Forces 13 101 12 [1,5,10,0,8,11,2,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step266238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step266239⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266240⟩, True.intro⟩, step266241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266242 : Forces 13 101 13 [1,5,10,0,8,0,2,11,9,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step266243 : Forces 13 101 13 [1,5,10,12,8,0,2,11,9,0,3,4] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step266244 : Forces 13 101 13 [1,5,10,0,8,12,2,11,9,0,3,4] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step266245 : Forces 13 101 13 [1,5,10,0,8,0,2,11,9,12,3,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step178316 : Forces 13 101 12 [1,5,10,0,8,0,2,11,9,0,3,4] [] Required := by
  refine splitGap ?_ step266242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step266243⟩, True.intro⟩, step266244⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178317 : Forces 13 101 12 [1,5,10,0,8,0,2,0,9,11,3,4] [] Required := by
  refine priced 10000 [(833,p 0x264a0e3c731458a41842082102),(1667,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step111075 : Forces 13 101 11 [1,5,10,0,8,0,2,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step178313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178314⟩, True.intro⟩, step178315⟩, True.intro⟩, step178316⟩, True.intro⟩, step178317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178318 : Forces 13 101 12 [1,5,0,10,8,0,2,0,9,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step266246 : Forces 13 101 13 [1,5,11,10,8,0,2,0,9,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step266247 : Forces 13 101 13 [1,5,11,10,8,12,2,0,9,0,3,4] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step266248 : Forces 13 101 13 [1,5,11,10,8,0,2,12,9,0,3,4] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step266249 : Forces 13 101 13 [1,5,11,10,8,0,2,0,9,12,3,4] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step178319 : Forces 13 101 12 [1,5,11,10,8,0,2,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step266246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266247⟩, True.intro⟩, step266248⟩, True.intro⟩, step266249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266250 : Forces 13 101 13 [1,5,0,10,8,11,2,0,9,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step266251 : Forces 13 101 13 [1,5,12,10,8,11,2,0,9,0,3,4] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step266252 : Forces 13 101 13 [1,5,0,10,8,11,2,12,9,0,3,4] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step266253 : Forces 13 101 13 [1,5,0,10,8,11,2,0,9,12,3,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step178320 : Forces 13 101 12 [1,5,0,10,8,11,2,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step266250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266251⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266252⟩, True.intro⟩, step266253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266254 : Forces 13 101 13 [1,5,0,10,8,0,2,11,9,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step266255 : Forces 13 101 13 [1,5,12,10,8,0,2,11,9,0,3,4] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step266256 : Forces 13 101 13 [1,5,0,10,8,12,2,11,9,0,3,4] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step266257 : Forces 13 101 13 [1,5,0,10,8,0,2,11,9,12,3,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step178321 : Forces 13 101 12 [1,5,0,10,8,0,2,11,9,0,3,4] [] Required := by
  refine splitGap ?_ step266254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266255⟩, True.intro⟩, True.intro⟩, step266256⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178322 : Forces 13 101 12 [1,5,0,10,8,0,2,0,9,11,3,4] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step111076 : Forces 13 101 11 [1,5,0,10,8,0,2,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step178318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178319⟩, True.intro⟩, True.intro⟩, step178320⟩, True.intro⟩, step178321⟩, True.intro⟩, step178322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178323 : Forces 13 101 12 [1,5,0,0,8,10,2,0,9,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step355996 : Forces 13 101 14 [1,5,11,0,8,10,2,0,9,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step407389 : Forces 13 101 15 [1,5,11,13,8,10,2,0,9,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step407390 : Forces 13 101 15 [1,5,11,13,8,10,2,14,9,0,3,4] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step407391 : Forces 13 101 15 [1,5,11,13,8,10,2,0,9,14,3,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step355997 : Forces 13 101 14 [1,5,11,13,8,10,2,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step407389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407390⟩, True.intro⟩, step407391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407392 : Forces 13 101 15 [1,5,11,0,8,10,2,13,9,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step407393 : Forces 13 101 15 [1,5,11,14,8,10,2,13,9,0,3,4] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step407394 : Forces 13 101 15 [1,5,11,0,8,10,2,13,9,14,3,4] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step355998 : Forces 13 101 14 [1,5,11,0,8,10,2,13,9,0,3,4] [] Required := by
  refine splitGap ?_ step407392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step407393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355999 : Forces 13 101 14 [1,5,11,0,8,10,2,0,9,13,3,4] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step266258 : Forces 13 101 13 [1,5,11,0,8,10,2,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step355996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step355997⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355998⟩, True.intro⟩, step355999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178324 : Forces 13 101 12 [1,5,11,0,8,10,2,0,9,0,3,4] [] Required := by
  refine advance 5 7 ?_ step266258
  decide +kernel

theorem step356000 : Forces 13 101 14 [1,5,0,11,8,10,2,0,9,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step356001 : Forces 13 101 14 [1,5,13,11,8,10,2,0,9,0,3,4] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step356002 : Forces 13 101 14 [1,5,0,11,8,10,2,13,9,0,3,4] [] Required := by
  refine priced 10005 [(333,p 0x326292314818a38c518528a3c718838c2),(334,p 0x19314918a40c51c5a8c3c718838c2)] ?_
  decide +kernel

theorem step356003 : Forces 13 101 14 [1,5,0,11,8,10,2,0,9,13,3,4] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step266259 : Forces 13 101 13 [1,5,0,11,8,10,2,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step356000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356001⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356002⟩, True.intro⟩, step356003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178325 : Forces 13 101 12 [1,5,0,11,8,10,2,0,9,0,3,4] [] Required := by
  refine advance 5 7 ?_ step266259
  decide +kernel

theorem step178326 : Forces 13 101 12 [1,5,0,0,8,10,2,11,9,0,3,4] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step178327 : Forces 13 101 12 [1,5,0,0,8,10,2,0,9,11,3,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step111077 : Forces 13 101 11 [1,5,0,0,8,10,2,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step178323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178324⟩, step178325⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178326⟩, True.intro⟩, step178327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178328 : Forces 13 101 12 [1,5,0,0,8,0,2,10,9,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step356004 : Forces 13 101 14 [1,5,11,0,8,0,2,10,9,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step356005 : Forces 13 101 14 [1,5,11,13,8,0,2,10,9,0,3,4] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step356006 : Forces 13 101 14 [1,5,11,0,8,13,2,10,9,0,3,4] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step356007 : Forces 13 101 14 [1,5,11,0,8,0,2,10,9,13,3,4] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step266260 : Forces 13 101 13 [1,5,11,0,8,0,2,10,9,0,3,4] [] Required := by
  refine splitGap ?_ step356004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356005⟩, True.intro⟩, step356006⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178329 : Forces 13 101 12 [1,5,11,0,8,0,2,10,9,0,3,4] [] Required := by
  refine advance 6 8 ?_ step266260
  decide +kernel

theorem step178330 : Forces 13 101 12 [1,5,0,11,8,0,2,10,9,0,3,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step178331 : Forces 13 101 12 [1,5,0,0,8,11,2,10,9,0,3,4] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step178332 : Forces 13 101 12 [1,5,0,0,8,0,2,10,9,11,3,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step111078 : Forces 13 101 11 [1,5,0,0,8,0,2,10,9,0,3,4] [] Required := by
  refine splitGap ?_ step178328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178329⟩, step178330⟩, True.intro⟩, step178331⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111079 : Forces 13 101 11 [1,5,0,0,8,0,2,0,9,10,3,4] [] Required := by
  refine priced 4 [(1,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step58674 : Forces 13 101 10 [1,5,0,0,8,0,2,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step111074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111075⟩, step111076⟩, True.intro⟩, step111077⟩, True.intro⟩, step111078⟩, True.intro⟩, step111079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111080 : Forces 13 101 11 [1,5,0,0,8,0,2,0,0,9,3,4] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step111081 : Forces 13 101 11 [1,5,10,0,8,0,2,0,0,9,3,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step178333 : Forces 13 101 12 [1,5,0,10,8,0,2,0,0,9,3,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step178334 : Forces 13 101 12 [1,5,11,10,8,0,2,0,0,9,3,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step178335 : Forces 13 101 12 [1,5,0,10,8,11,2,0,0,9,3,4] [] Required := by
  refine priced 8 [(1,p 0xba2420e1c318818c2),(1,p 0xaa2420e1c318818c2),(1,p 0x1544841c18c6),(1,p 0x1344841c18c6)] ?_
  decide +kernel

theorem step407395 : Forces 13 101 15 [1,5,0,10,8,0,2,11,0,9,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step433605 : Forces 13 101 16 [1,5,14,10,8,0,2,11,0,9,3,4] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step433606 : Forces 13 101 16 [1,5,14,10,8,15,2,11,0,9,3,4] [] Required := by
  refine priced 2 [(2,p 0x4a52)] ?_
  decide +kernel

theorem step433607 : Forces 13 101 16 [1,5,14,10,8,0,2,11,15,9,3,4] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step407396 : Forces 13 101 15 [1,5,14,10,8,0,2,11,0,9,3,4] [] Required := by
  refine splitGap ?_ step433605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433606⟩, True.intro⟩, True.intro⟩, step433607⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407397 : Forces 13 101 15 [1,5,0,10,8,14,2,11,0,9,3,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step407398 : Forces 13 101 15 [1,5,0,10,8,0,2,11,14,9,3,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step356008 : Forces 13 101 14 [1,5,0,10,8,0,2,11,0,9,3,4] [] Required := by
  refine splitGap ?_ step407395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407396⟩, True.intro⟩, True.intro⟩, step407397⟩, True.intro⟩, True.intro⟩, step407398⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266261 : Forces 13 101 13 [1,5,0,10,8,0,2,11,0,9,3,4] [] Required := by
  refine advance 6 8 ?_ step356008
  decide +kernel

theorem step178336 : Forces 13 101 12 [1,5,0,10,8,0,2,11,0,9,3,4] [] Required := by
  refine advance 9 11 ?_ step266261
  decide +kernel

theorem step356009 : Forces 13 101 14 [1,5,0,10,8,0,2,0,11,9,3,4] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step356010 : Forces 13 101 14 [1,5,13,10,8,0,2,0,11,9,3,4] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step356011 : Forces 13 101 14 [1,5,0,10,8,13,2,0,11,9,3,4] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step356012 : Forces 13 101 14 [1,5,0,10,8,0,2,13,11,9,3,4] [] Required := by
  refine priced 84 [(3,p 0x4c9314418834518828c2),(6,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step266262 : Forces 13 101 13 [1,5,0,10,8,0,2,0,11,9,3,4] [] Required := by
  refine splitGap ?_ step356009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356010⟩, True.intro⟩, True.intro⟩, step356011⟩, True.intro⟩, step356012⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178337 : Forces 13 101 12 [1,5,0,10,8,0,2,0,11,9,3,4] [] Required := by
  refine advance 9 11 ?_ step266262
  decide +kernel

theorem step111082 : Forces 13 101 11 [1,5,0,10,8,0,2,0,0,9,3,4] [] Required := by
  refine splitGap ?_ step178333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178334⟩, True.intro⟩, True.intro⟩, step178335⟩, True.intro⟩, step178336⟩, step178337⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111083 : Forces 13 101 11 [1,5,0,0,8,10,2,0,0,9,3,4] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step111084 : Forces 13 101 11 [1,5,0,0,8,0,2,10,0,9,3,4] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step111085 : Forces 13 101 11 [1,5,0,0,8,0,2,0,10,9,3,4] [] Required := by
  refine priced 4 [(1,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step58675 : Forces 13 101 10 [1,5,0,0,8,0,2,0,0,9,3,4] [] Required := by
  refine splitGap ?_ step111080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111081⟩, step111082⟩, True.intro⟩, step111083⟩, True.intro⟩, step111084⟩, step111085⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
