import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32721 : Forces 13 101 9 [1,3,7,0,0,0,5,0,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a278a41852082902),(1,p 0xc98b5194c941c89e68841842082102),(1,p 0xc98b5134c841c79a2908)] ?_
  decide +kernel

theorem step32722 : Forces 13 101 9 [1,3,7,8,0,0,5,0,0,6,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a3299283913c52902946),(1,p 0x19316a2a99283913c52902946)] ?_
  decide +kernel

theorem step70075 : Forces 13 101 10 [1,3,7,0,8,0,5,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step70076 : Forces 13 101 10 [1,3,7,9,8,0,5,0,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step292178 : Forces 13 101 13 [1,3,7,0,8,9,5,0,0,6,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d4659250712830841478a41852082902),(1,p 0x19316a32992838841868841842082102),(1,p 0xc98b5134c841c2908)] ?_
  decide +kernel

theorem step292179 : Forces 13 101 13 [1,3,7,12,8,9,5,0,0,6,0,2] [] Required := by
  refine collision 1 4 4 7 22 ?_
  decide +kernel

theorem step292180 : Forces 13 101 13 [1,3,7,0,8,9,5,12,0,6,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step370901 : Forces 13 101 14 [1,3,7,0,8,9,5,0,12,6,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step370902 : Forces 13 101 14 [1,3,7,13,8,9,5,0,12,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a),(1,p 0x64c5a862d24c941c420c),(1,p 0x19316a26420e)] ?_
  decide +kernel

theorem step370903 : Forces 13 101 14 [1,3,7,0,8,9,5,13,12,6,0,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step370904 : Forces 13 101 14 [1,3,7,0,8,9,5,0,12,6,13,2] [] Required := by
  refine priced 8 [(1,p 0x44841c58841842082102),(3,p 0x44841c2108)] ?_
  decide +kernel

theorem step292181 : Forces 13 101 13 [1,3,7,0,8,9,5,0,12,6,0,2] [] Required := by
  refine splitGap ?_ step370901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step370902⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370903⟩, True.intro⟩, True.intro⟩, step370904⟩, True.intro⟩
  decide +kernel

theorem step292182 : Forces 13 101 13 [1,3,7,0,8,9,5,0,0,6,12,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step201594 : Forces 13 101 12 [1,3,7,0,8,9,5,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step292178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step292179⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292180⟩, step292181⟩, True.intro⟩, step292182⟩, True.intro⟩
  decide +kernel

theorem step127424 : Forces 13 101 11 [1,3,7,0,8,9,5,0,0,6,0,2] [] Required := by
  refine advance 0 3 ?_ step201594
  decide +kernel

theorem step70077 : Forces 13 101 10 [1,3,7,0,8,9,5,0,0,6,0,2] [] Required := by
  refine advance 1 3 ?_ step127424
  decide +kernel

theorem step292183 : Forces 13 101 13 [1,3,7,0,8,0,5,9,0,6,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step292184 : Forces 13 101 13 [1,3,7,12,8,0,5,9,0,6,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a324a50252722398a),(1,p 0x19316a2a4a50252722398a)] ?_
  decide +kernel

theorem step370905 : Forces 13 101 14 [1,3,7,0,8,12,5,9,0,6,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step370906 : Forces 13 101 14 [1,3,7,13,8,12,5,9,0,6,0,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step436788 : Forces 13 101 16 [1,3,7,0,8,12,5,9,13,6,0,2] [15] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step436789 : Forces 13 101 16 [1,3,7,15,8,12,5,9,13,6,0,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step436790 : Forces 13 101 16 [1,3,7,0,8,12,5,9,13,6,15,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step415074 : Forces 13 101 15 [1,3,7,0,8,12,5,9,13,6,0,2] [] Required := by
  refine splitGap ?_ step436788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436790⟩, True.intro⟩
  decide +kernel

theorem step370907 : Forces 13 101 14 [1,3,7,0,8,12,5,9,13,6,0,2] [] Required := by
  refine advance 6 8 ?_ step415074
  decide +kernel

theorem step446031 : Forces 13 101 17 [1,3,7,0,8,12,5,9,0,6,13,2] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step446032 : Forces 13 101 17 [1,3,7,16,8,12,5,9,0,6,13,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step446033 : Forces 13 101 17 [1,3,7,0,8,12,5,9,16,6,13,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step436791 : Forces 13 101 16 [1,3,7,0,8,12,5,9,0,6,13,2] [] Required := by
  refine splitGap ?_ step446031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446032⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446033⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415075 : Forces 13 101 15 [1,3,7,0,8,12,5,9,0,6,13,2] [] Required := by
  refine advance 10 12 ?_ step436791
  decide +kernel

theorem step370908 : Forces 13 101 14 [1,3,7,0,8,12,5,9,0,6,13,2] [] Required := by
  refine advance 6 8 ?_ step415075
  decide +kernel

theorem step292185 : Forces 13 101 13 [1,3,7,0,8,12,5,9,0,6,0,2] [] Required := by
  refine splitGap ?_ step370905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step370906⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370907⟩, True.intro⟩, step370908⟩, True.intro⟩
  decide +kernel

theorem step292186 : Forces 13 101 13 [1,3,7,0,8,0,5,9,12,6,0,2] [] Required := by
  refine priced 6 [(1,p 0x64c5a862d244831458a41842082102)] ?_
  decide +kernel

theorem step292187 : Forces 13 101 13 [1,3,7,0,8,0,5,9,0,6,12,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step201595 : Forces 13 101 12 [1,3,7,0,8,0,5,9,0,6,0,2] [] Required := by
  refine splitGap ?_ step292183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step292184⟩, True.intro⟩, step292185⟩, True.intro⟩, True.intro⟩, step292186⟩, True.intro⟩, step292187⟩, True.intro⟩
  decide +kernel

theorem step127425 : Forces 13 101 11 [1,3,7,0,8,0,5,9,0,6,0,2] [] Required := by
  refine advance 0 3 ?_ step201595
  decide +kernel

theorem step70078 : Forces 13 101 10 [1,3,7,0,8,0,5,9,0,6,0,2] [] Required := by
  refine advance 1 3 ?_ step127425
  decide +kernel

theorem step292188 : Forces 13 101 13 [1,3,7,0,8,0,5,0,9,6,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step292189 : Forces 13 101 13 [1,3,7,12,8,0,5,0,9,6,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a18b493250722398a),(1,p 0xc98b513250722398a)] ?_
  decide +kernel

theorem step370909 : Forces 13 101 14 [1,3,7,0,8,12,5,0,9,6,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step370910 : Forces 13 101 14 [1,3,7,13,8,12,5,0,9,6,0,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step370911 : Forces 13 101 14 [1,3,7,0,8,12,5,13,9,6,0,2] [] Required := by
  refine priced 6 [(1,p 0xc98b50c5a458a41842082102)] ?_
  decide +kernel

theorem step370912 : Forces 13 101 14 [1,3,7,0,8,12,5,0,9,6,13,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step292190 : Forces 13 101 13 [1,3,7,0,8,12,5,0,9,6,0,2] [] Required := by
  refine splitGap ?_ step370909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step370910⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370911⟩, True.intro⟩, True.intro⟩, step370912⟩, True.intro⟩
  decide +kernel

theorem step292191 : Forces 13 101 13 [1,3,7,0,8,0,5,12,9,6,0,2] [] Required := by
  refine priced 6 [(1,p 0x64c5a862d244831458a41842082102)] ?_
  decide +kernel

theorem step292192 : Forces 13 101 13 [1,3,7,0,8,0,5,0,9,6,12,2] [] Required := by
  refine priced 10002 [(1429,p 0x2a4a0e3c731458a41842082102),(1428,p 0x22420e3c63142108)] ?_
  decide +kernel

theorem step201596 : Forces 13 101 12 [1,3,7,0,8,0,5,0,9,6,0,2] [] Required := by
  refine splitGap ?_ step292188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step292189⟩, True.intro⟩, step292190⟩, True.intro⟩, step292191⟩, True.intro⟩, True.intro⟩, step292192⟩, True.intro⟩
  decide +kernel

theorem step127426 : Forces 13 101 11 [1,3,7,0,8,0,5,0,9,6,0,2] [] Required := by
  refine advance 0 3 ?_ step201596
  decide +kernel

theorem step70079 : Forces 13 101 10 [1,3,7,0,8,0,5,0,9,6,0,2] [] Required := by
  refine advance 1 3 ?_ step127426
  decide +kernel

theorem step70080 : Forces 13 101 10 [1,3,7,0,8,0,5,0,0,6,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step32723 : Forces 13 101 9 [1,3,7,0,8,0,5,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step70075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70076⟩, True.intro⟩, step70077⟩, True.intro⟩, step70078⟩, step70079⟩, True.intro⟩, step70080⟩, True.intro⟩
  decide +kernel

theorem step70081 : Forces 13 101 10 [1,3,7,0,0,8,5,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062278a41852082902),(1,p 0x64c5a8ca64a0e21061e68841842082102),(1,p 0x3262d44d321071a2908)] ?_
  decide +kernel

theorem step70082 : Forces 13 101 10 [1,3,7,9,0,8,5,0,0,6,0,2] [] Required := by
  refine priced 10004 [(167,p 0x3262d4655290714831120a40e51872883942),(833,p 0x64c5a8ca64a0e21061e3148),(1000,p 0x64c5a8aa6420e21061a2948)] ?_
  decide +kernel

theorem step292193 : Forces 13 101 13 [1,3,7,0,9,8,5,0,0,6,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d4659250712830841478a41852082902),(1,p 0x19316a32992838841868841842082102),(1,p 0xc98b5134c841c2908)] ?_
  decide +kernel

theorem step292194 : Forces 13 101 13 [1,3,7,12,9,8,5,0,0,6,0,2] [] Required := by
  refine collision 1 4 4 7 22 ?_
  decide +kernel

theorem step292195 : Forces 13 101 13 [1,3,7,0,9,8,5,12,0,6,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step415076 : Forces 13 101 15 [1,3,7,0,9,8,5,0,12,6,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step415077 : Forces 13 101 15 [1,3,7,14,9,8,5,0,12,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a),(1,p 0x64c5a862d24c941c420c),(1,p 0x19316a26420e)] ?_
  decide +kernel

theorem step415078 : Forces 13 101 15 [1,3,7,0,9,8,5,14,12,6,0,2] [] Required := by
  refine priced 16 [(1,p 0xc98b50c5a478c41852082902),(5,p 0xc5ac2108)] ?_
  decide +kernel

theorem step415079 : Forces 13 101 15 [1,3,7,0,9,8,5,0,12,6,14,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step370913 : Forces 13 101 14 [1,3,7,0,9,8,5,0,12,6,0,2] [] Required := by
  refine splitGap ?_ step415076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step415077⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415078⟩, True.intro⟩, True.intro⟩, step415079⟩, True.intro⟩
  decide +kernel

theorem step292196 : Forces 13 101 13 [1,3,7,0,9,8,5,0,12,6,0,2] [] Required := by
  refine advance 5 7 ?_ step370913
  decide +kernel

theorem step292197 : Forces 13 101 13 [1,3,7,0,9,8,5,0,0,6,12,2] [] Required := by
  refine priced 10000 [(3333,p 0x5512107162106),(3334,p 0x264210)] ?_
  decide +kernel

theorem step201597 : Forces 13 101 12 [1,3,7,0,9,8,5,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step292193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step292194⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292195⟩, step292196⟩, True.intro⟩, step292197⟩, True.intro⟩
  decide +kernel

theorem step127427 : Forces 13 101 11 [1,3,7,0,9,8,5,0,0,6,0,2] [] Required := by
  refine advance 0 3 ?_ step201597
  decide +kernel

theorem step70083 : Forces 13 101 10 [1,3,7,0,9,8,5,0,0,6,0,2] [] Required := by
  refine advance 1 3 ?_ step127427
  decide +kernel

theorem step70084 : Forces 13 101 10 [1,3,7,0,0,8,5,9,0,6,0,2] [] Required := by
  refine priced 16 [(1,p 0x19316a2a525025272258841842082102),(2,p 0xc98b51529281e58841842082102),(1,p 0xc98b51525281e2108)] ?_
  decide +kernel

theorem step292198 : Forces 13 101 13 [1,3,7,0,0,8,5,0,9,6,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e25062278a41852082902),(1,p 0x3262d43169264a0e21061e68841842082102),(1,p 0xc98b51321071a2908)] ?_
  decide +kernel

theorem step292199 : Forces 13 101 13 [1,3,7,12,0,8,5,0,9,6,0,2] [] Required := by
  refine priced 10002 [(286,p 0x19316a18b49729071483111ca40c51862883142),(571,p 0x3262d431692a4a0e21061e3148),(1143,p 0xc98b51321071a2948)] ?_
  decide +kernel

theorem step415080 : Forces 13 101 15 [1,3,7,0,12,8,5,0,9,6,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step415081 : Forces 13 101 15 [1,3,7,14,12,8,5,0,9,6,0,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step415082 : Forces 13 101 15 [1,3,7,0,12,8,5,14,9,6,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b50c5a458841842082102),(1,p 0x64c5a858841842082102)] ?_
  decide +kernel

theorem step415083 : Forces 13 101 15 [1,3,7,0,12,8,5,0,9,6,14,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step370914 : Forces 13 101 14 [1,3,7,0,12,8,5,0,9,6,0,2] [] Required := by
  refine splitGap ?_ step415080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step415081⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415082⟩, True.intro⟩, True.intro⟩, step415083⟩, True.intro⟩
  decide +kernel

theorem step292200 : Forces 13 101 13 [1,3,7,0,12,8,5,0,9,6,0,2] [] Required := by
  refine advance 5 7 ?_ step370914
  decide +kernel

theorem step292201 : Forces 13 101 13 [1,3,7,0,0,8,5,12,9,6,0,2] [] Required := by
  refine priced 10000 [(357,p 0x64c5a862d231682278c41862083102),(893,p 0x3262d431691e58841842082102),(893,p 0x316b1a2108)] ?_
  decide +kernel

theorem step292202 : Forces 13 101 13 [1,3,7,0,0,8,5,0,9,6,12,2] [] Required := by
  refine priced 10001 [(1667,p 0x264a0e21061e58841842082102),(1666,p 0x21081a2108)] ?_
  decide +kernel

theorem step201598 : Forces 13 101 12 [1,3,7,0,0,8,5,0,9,6,0,2] [] Required := by
  refine splitGap ?_ step292198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step292199⟩, step292200⟩, True.intro⟩, True.intro⟩, step292201⟩, True.intro⟩, True.intro⟩, step292202⟩, True.intro⟩
  decide +kernel

theorem step127428 : Forces 13 101 11 [1,3,7,0,0,8,5,0,9,6,0,2] [] Required := by
  refine advance 0 3 ?_ step201598
  decide +kernel

theorem step70085 : Forces 13 101 10 [1,3,7,0,0,8,5,0,9,6,0,2] [] Required := by
  refine advance 1 3 ?_ step127428
  decide +kernel

theorem step70086 : Forces 13 101 10 [1,3,7,0,0,8,5,0,0,6,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step32724 : Forces 13 101 9 [1,3,7,0,0,8,5,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step70081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70082⟩, step70083⟩, True.intro⟩, True.intro⟩, step70084⟩, step70085⟩, True.intro⟩, step70086⟩, True.intro⟩
  decide +kernel

theorem step70087 : Forces 13 101 10 [1,3,7,0,0,0,5,8,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a278a41852082902),(1,p 0x64c5a8c92940949c89e68841842082102),(1,p 0x3262d44c94a079a2908)] ?_
  decide +kernel

theorem step70088 : Forces 13 101 10 [1,3,7,9,0,0,5,8,0,6,0,2] [] Required := by
  refine priced 10000 [(714,p 0x3262d464a4a0524e4cf18a40a51852882942),(238,p 0x64c5a8a94940949c89a2948),(1191,p 0x3262d44c94a079a2948)] ?_
  decide +kernel

theorem step292203 : Forces 13 101 13 [1,3,7,0,9,0,5,8,0,6,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step292204 : Forces 13 101 13 [1,3,7,12,9,0,5,8,0,6,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a324a50252722398a),(1,p 0x19316a2a4a50252722398a)] ?_
  decide +kernel

theorem step292205 : Forces 13 101 13 [1,3,7,0,9,12,5,8,0,6,0,2] [] Required := by
  refine priced 5 [(1,p 0x64c5a8a94940949c58841842082102),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step292206 : Forces 13 101 13 [1,3,7,0,9,0,5,8,12,6,0,2] [] Required := by
  refine priced 6 [(1,p 0x64c5a862d244831458a41842082102)] ?_
  decide +kernel

theorem step292207 : Forces 13 101 13 [1,3,7,0,9,0,5,8,0,6,12,2] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step201599 : Forces 13 101 12 [1,3,7,0,9,0,5,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step292203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step292204⟩, True.intro⟩, step292205⟩, True.intro⟩, True.intro⟩, step292206⟩, True.intro⟩, step292207⟩, True.intro⟩
  decide +kernel

theorem step127429 : Forces 13 101 11 [1,3,7,0,9,0,5,8,0,6,0,2] [] Required := by
  refine advance 0 3 ?_ step201599
  decide +kernel

theorem step70089 : Forces 13 101 10 [1,3,7,0,9,0,5,8,0,6,0,2] [] Required := by
  refine advance 1 3 ?_ step127429
  decide +kernel

theorem step70090 : Forces 13 101 10 [1,3,7,0,0,9,5,8,0,6,0,2] [] Required := by
  refine priced 16 [(1,p 0x19316a2a525025272258841842082102),(2,p 0xc98b51529281e58841842082102),(1,p 0xc98b51525281e2108)] ?_
  decide +kernel

theorem step70091 : Forces 13 101 10 [1,3,7,0,0,0,5,8,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a278a41852082902),(1,p 0xc98b50c5a489e68841842082102),(1,p 0x64c5a879a2908)] ?_
  decide +kernel

theorem step70092 : Forces 13 101 10 [1,3,7,0,0,0,5,8,0,6,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step32725 : Forces 13 101 9 [1,3,7,0,0,0,5,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step70087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70088⟩, step70089⟩, step70090⟩, True.intro⟩, True.intro⟩, step70091⟩, True.intro⟩, step70092⟩, True.intro⟩
  decide +kernel

theorem step32726 : Forces 13 101 9 [1,3,7,0,0,0,5,0,8,6,0,2] [] Required := by
  refine priced 10003 [(417,p 0x64c5a862d254a41c89e68a41852082902),(833,p 0x64c5a862d254941c89e58841842082102),(417,p 0x64c5a862d254941c79e58841842082102),(1666,p 0x1a294a)] ?_
  decide +kernel

theorem step32727 : Forces 13 101 9 [1,3,7,0,0,0,5,0,0,6,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step14556 : Forces 13 101 8 [1,3,7,0,0,0,5,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step32721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32722⟩, step32723⟩, step32724⟩, True.intro⟩, step32725⟩, step32726⟩, True.intro⟩, step32727⟩, True.intro⟩
  decide +kernel

theorem step32728 : Forces 13 101 9 [1,3,0,7,0,0,5,0,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step32729 : Forces 13 101 9 [1,3,8,7,0,0,5,0,0,6,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a3299283913c52902946),(1,p 0x19316a2a99283913c52902946)] ?_
  decide +kernel

theorem step70093 : Forces 13 101 10 [1,3,0,7,8,0,5,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step70094 : Forces 13 101 10 [1,3,9,7,8,0,5,0,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step127430 : Forces 13 101 11 [1,3,0,7,8,9,5,0,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step127431 : Forces 13 101 11 [1,3,10,7,8,9,5,0,0,6,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step127432 : Forces 13 101 11 [1,3,0,7,8,9,5,10,0,6,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step201600 : Forces 13 101 12 [1,3,0,7,8,9,5,0,10,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step201601 : Forces 13 101 12 [1,3,11,7,8,9,5,0,10,6,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step201602 : Forces 13 101 12 [1,3,0,7,8,9,5,11,10,6,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step201603 : Forces 13 101 12 [1,3,0,7,8,9,5,0,10,6,11,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step127433 : Forces 13 101 11 [1,3,0,7,8,9,5,0,10,6,0,2] [] Required := by
  refine splitGap ?_ step201600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201601⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201602⟩, True.intro⟩, True.intro⟩, step201603⟩, True.intro⟩
  decide +kernel

theorem step201604 : Forces 13 101 12 [1,3,0,7,8,9,5,0,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step201605 : Forces 13 101 12 [1,3,11,7,8,9,5,0,0,6,10,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step201606 : Forces 13 101 12 [1,3,0,7,8,9,5,11,0,6,10,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step201607 : Forces 13 101 12 [1,3,0,7,8,9,5,0,11,6,10,2] [] Required := by
  refine collision 3 7 8 12 29 ?_
  decide +kernel

theorem step127434 : Forces 13 101 11 [1,3,0,7,8,9,5,0,0,6,10,2] [] Required := by
  refine splitGap ?_ step201604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201606⟩, step201607⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70095 : Forces 13 101 10 [1,3,0,7,8,9,5,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step127430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127431⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127432⟩, step127433⟩, True.intro⟩, step127434⟩, True.intro⟩
  decide +kernel

theorem step127435 : Forces 13 101 11 [1,3,0,7,8,0,5,9,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step127436 : Forces 13 101 11 [1,3,10,7,8,0,5,9,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step127437 : Forces 13 101 11 [1,3,0,7,8,10,5,9,0,6,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step127438 : Forces 13 101 11 [1,3,0,7,8,0,5,9,10,6,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step201608 : Forces 13 101 12 [1,3,0,7,8,0,5,9,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step201609 : Forces 13 101 12 [1,3,11,7,8,0,5,9,0,6,10,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step201610 : Forces 13 101 12 [1,3,0,7,8,11,5,9,0,6,10,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step201611 : Forces 13 101 12 [1,3,0,7,8,0,5,9,11,6,10,2] [] Required := by
  refine priced 9999 [(833,p 0x4c831439882c518828c2),(278,p 0x44731431882c518828c2),(833,p 0x318c)] ?_
  decide +kernel

theorem step127439 : Forces 13 101 11 [1,3,0,7,8,0,5,9,0,6,10,2] [] Required := by
  refine splitGap ?_ step201608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201609⟩, True.intro⟩, True.intro⟩, step201610⟩, True.intro⟩, True.intro⟩, step201611⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70096 : Forces 13 101 10 [1,3,0,7,8,0,5,9,0,6,0,2] [] Required := by
  refine splitGap ?_ step127435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127436⟩, True.intro⟩, True.intro⟩, step127437⟩, True.intro⟩, True.intro⟩, step127438⟩, True.intro⟩, step127439⟩, True.intro⟩
  decide +kernel

theorem step70097 : Forces 13 101 10 [1,3,0,7,8,0,5,0,9,6,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step70098 : Forces 13 101 10 [1,3,0,7,8,0,5,0,0,6,9,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step32730 : Forces 13 101 9 [1,3,0,7,8,0,5,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step70093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70094⟩, True.intro⟩, True.intro⟩, step70095⟩, True.intro⟩, step70096⟩, step70097⟩, True.intro⟩, step70098⟩, True.intro⟩
  decide +kernel

theorem step70099 : Forces 13 101 10 [1,3,0,7,0,8,5,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step70100 : Forces 13 101 10 [1,3,9,7,0,8,5,0,0,6,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step127440 : Forces 13 101 11 [1,3,0,7,9,8,5,0,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step127441 : Forces 13 101 11 [1,3,10,7,9,8,5,0,0,6,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step201612 : Forces 13 101 12 [1,3,0,7,9,8,5,10,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step201613 : Forces 13 101 12 [1,3,11,7,9,8,5,10,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step201614 : Forces 13 101 12 [1,3,0,7,9,8,5,10,11,6,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step201615 : Forces 13 101 12 [1,3,0,7,9,8,5,10,0,6,11,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step127442 : Forces 13 101 11 [1,3,0,7,9,8,5,10,0,6,0,2] [] Required := by
  refine splitGap ?_ step201612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201614⟩, True.intro⟩, step201615⟩, True.intro⟩
  decide +kernel

theorem step127443 : Forces 13 101 11 [1,3,0,7,9,8,5,0,10,6,0,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step127444 : Forces 13 101 11 [1,3,0,7,9,8,5,0,0,6,10,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step70101 : Forces 13 101 10 [1,3,0,7,9,8,5,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step127440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127442⟩, step127443⟩, True.intro⟩, step127444⟩, True.intro⟩
  decide +kernel

theorem step127445 : Forces 13 101 11 [1,3,0,7,0,8,5,9,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step127446 : Forces 13 101 11 [1,3,10,7,0,8,5,9,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step201616 : Forces 13 101 12 [1,3,0,7,10,8,5,9,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step201617 : Forces 13 101 12 [1,3,11,7,10,8,5,9,0,6,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step201618 : Forces 13 101 12 [1,3,0,7,10,8,5,9,11,6,0,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step201619 : Forces 13 101 12 [1,3,0,7,10,8,5,9,0,6,11,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step127447 : Forces 13 101 11 [1,3,0,7,10,8,5,9,0,6,0,2] [] Required := by
  refine splitGap ?_ step201616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201617⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201618⟩, True.intro⟩, step201619⟩, True.intro⟩
  decide +kernel

theorem step127448 : Forces 13 101 11 [1,3,0,7,0,8,5,9,10,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step201620 : Forces 13 101 12 [1,3,0,7,0,8,5,9,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step201621 : Forces 13 101 12 [1,3,11,7,0,8,5,9,0,6,10,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step201622 : Forces 13 101 12 [1,3,0,7,11,8,5,9,0,6,10,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step201623 : Forces 13 101 12 [1,3,0,7,0,8,5,9,11,6,10,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step127449 : Forces 13 101 11 [1,3,0,7,0,8,5,9,0,6,10,2] [] Required := by
  refine splitGap ?_ step201620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201621⟩, True.intro⟩, step201622⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201623⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70102 : Forces 13 101 10 [1,3,0,7,0,8,5,9,0,6,0,2] [] Required := by
  refine splitGap ?_ step127445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127446⟩, True.intro⟩, step127447⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127448⟩, True.intro⟩, step127449⟩, True.intro⟩
  decide +kernel

theorem step70103 : Forces 13 101 10 [1,3,0,7,0,8,5,0,9,6,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step127450 : Forces 13 101 11 [1,3,0,7,0,8,5,0,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step127451 : Forces 13 101 11 [1,3,10,7,0,8,5,0,0,6,9,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step127452 : Forces 13 101 11 [1,3,0,7,10,8,5,0,0,6,9,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step127453 : Forces 13 101 11 [1,3,0,7,0,8,5,10,0,6,9,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step292208 : Forces 13 101 13 [1,3,0,7,0,8,5,0,10,6,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step292209 : Forces 13 101 13 [1,3,12,7,0,8,5,0,10,6,9,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step292210 : Forces 13 101 13 [1,3,0,7,12,8,5,0,10,6,9,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step292211 : Forces 13 101 13 [1,3,0,7,0,8,5,12,10,6,9,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step201624 : Forces 13 101 12 [1,3,0,7,0,8,5,0,10,6,9,2] [] Required := by
  refine splitGap ?_ step292208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292209⟩, True.intro⟩, step292210⟩, True.intro⟩, True.intro⟩, step292211⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127454 : Forces 13 101 11 [1,3,0,7,0,8,5,0,10,6,9,2] [] Required := by
  refine advance 10 12 ?_ step201624
  decide +kernel

theorem step70104 : Forces 13 101 10 [1,3,0,7,0,8,5,0,0,6,9,2] [] Required := by
  refine splitGap ?_ step127450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127451⟩, True.intro⟩, step127452⟩, True.intro⟩, True.intro⟩, step127453⟩, step127454⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32731 : Forces 13 101 9 [1,3,0,7,0,8,5,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step70099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70100⟩, True.intro⟩, step70101⟩, True.intro⟩, True.intro⟩, step70102⟩, step70103⟩, True.intro⟩, step70104⟩, True.intro⟩
  decide +kernel

theorem step70105 : Forces 13 101 10 [1,3,0,7,0,0,5,8,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step70106 : Forces 13 101 10 [1,3,9,7,0,0,5,8,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step127455 : Forces 13 101 11 [1,3,0,7,9,0,5,8,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step127456 : Forces 13 101 11 [1,3,10,7,9,0,5,8,0,6,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step201625 : Forces 13 101 12 [1,3,0,7,9,10,5,8,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step201626 : Forces 13 101 12 [1,3,11,7,9,10,5,8,0,6,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step201627 : Forces 13 101 12 [1,3,0,7,9,10,5,8,11,6,0,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step201628 : Forces 13 101 12 [1,3,0,7,9,10,5,8,0,6,11,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step127457 : Forces 13 101 11 [1,3,0,7,9,10,5,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step201625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201626⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201627⟩, True.intro⟩, step201628⟩, True.intro⟩
  decide +kernel

theorem step127458 : Forces 13 101 11 [1,3,0,7,9,0,5,8,10,6,0,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step127459 : Forces 13 101 11 [1,3,0,7,9,0,5,8,0,6,10,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step70107 : Forces 13 101 10 [1,3,0,7,9,0,5,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step127455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127456⟩, True.intro⟩, True.intro⟩, step127457⟩, True.intro⟩, True.intro⟩, step127458⟩, True.intro⟩, step127459⟩, True.intro⟩
  decide +kernel

theorem step127460 : Forces 13 101 11 [1,3,0,7,0,9,5,8,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step127461 : Forces 13 101 11 [1,3,10,7,0,9,5,8,0,6,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step201629 : Forces 13 101 12 [1,3,0,7,10,9,5,8,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step201630 : Forces 13 101 12 [1,3,11,7,10,9,5,8,0,6,0,2] [] Required := by
  refine collision 0 4 5 8 22 ?_
  decide +kernel

theorem step201631 : Forces 13 101 12 [1,3,0,7,10,9,5,8,11,6,0,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step201632 : Forces 13 101 12 [1,3,0,7,10,9,5,8,0,6,11,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step127462 : Forces 13 101 11 [1,3,0,7,10,9,5,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step201629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201630⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201631⟩, True.intro⟩, step201632⟩, True.intro⟩
  decide +kernel

theorem step127463 : Forces 13 101 11 [1,3,0,7,0,9,5,8,10,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step201633 : Forces 13 101 12 [1,3,0,7,0,9,5,8,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step201634 : Forces 13 101 12 [1,3,11,7,0,9,5,8,0,6,10,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step201635 : Forces 13 101 12 [1,3,0,7,11,9,5,8,0,6,10,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step201636 : Forces 13 101 12 [1,3,0,7,0,9,5,8,11,6,10,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step127464 : Forces 13 101 11 [1,3,0,7,0,9,5,8,0,6,10,2] [] Required := by
  refine splitGap ?_ step201633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201634⟩, True.intro⟩, step201635⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201636⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70108 : Forces 13 101 10 [1,3,0,7,0,9,5,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step127460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127461⟩, True.intro⟩, step127462⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127463⟩, True.intro⟩, step127464⟩, True.intro⟩
  decide +kernel

theorem step70109 : Forces 13 101 10 [1,3,0,7,0,0,5,8,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step127465 : Forces 13 101 11 [1,3,0,7,0,0,5,8,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step127466 : Forces 13 101 11 [1,3,10,7,0,0,5,8,0,6,9,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step127467 : Forces 13 101 11 [1,3,0,7,10,0,5,8,0,6,9,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step127468 : Forces 13 101 11 [1,3,0,7,0,10,5,8,0,6,9,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step127469 : Forces 13 101 11 [1,3,0,7,0,0,5,8,10,6,9,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step70110 : Forces 13 101 10 [1,3,0,7,0,0,5,8,0,6,9,2] [] Required := by
  refine splitGap ?_ step127465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127466⟩, True.intro⟩, step127467⟩, step127468⟩, True.intro⟩, True.intro⟩, step127469⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32732 : Forces 13 101 9 [1,3,0,7,0,0,5,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step70105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70106⟩, True.intro⟩, step70107⟩, step70108⟩, True.intro⟩, True.intro⟩, step70109⟩, True.intro⟩, step70110⟩, True.intro⟩
  decide +kernel

theorem step70111 : Forces 13 101 10 [1,3,0,7,0,0,5,0,8,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c9a239482c518828c2),(1,p 0x64c5a862d24c941c89e314824418820c2),(1,p 0x3262d44c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step70112 : Forces 13 101 10 [1,3,9,7,0,0,5,0,8,6,0,2] [] Required := by
  refine priced 5001 [(278,p 0x3262d431692a520e54f1ca40a51852882942),(833,p 0x3262d44c841c79a2948)] ?_
  decide +kernel

theorem step127470 : Forces 13 101 11 [1,3,0,7,9,0,5,0,8,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step127471 : Forces 13 101 11 [1,3,10,7,9,0,5,0,8,6,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step201637 : Forces 13 101 12 [1,3,0,7,9,10,5,0,8,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step201638 : Forces 13 101 12 [1,3,11,7,9,10,5,0,8,6,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step201639 : Forces 13 101 12 [1,3,0,7,9,10,5,11,8,6,0,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step201640 : Forces 13 101 12 [1,3,0,7,9,10,5,0,8,6,11,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step127472 : Forces 13 101 11 [1,3,0,7,9,10,5,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step201637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201638⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201639⟩, True.intro⟩, True.intro⟩, step201640⟩, True.intro⟩
  decide +kernel

theorem step127473 : Forces 13 101 11 [1,3,0,7,9,0,5,10,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step127474 : Forces 13 101 11 [1,3,0,7,9,0,5,0,8,6,10,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step70113 : Forces 13 101 10 [1,3,0,7,9,0,5,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step127470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127471⟩, True.intro⟩, True.intro⟩, step127472⟩, True.intro⟩, step127473⟩, True.intro⟩, True.intro⟩, step127474⟩, True.intro⟩
  decide +kernel

theorem step70114 : Forces 13 101 10 [1,3,0,7,0,9,5,0,8,6,0,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step70115 : Forces 13 101 10 [1,3,0,7,0,0,5,9,8,6,0,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step127475 : Forces 13 101 11 [1,3,0,7,0,0,5,0,8,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step127476 : Forces 13 101 11 [1,3,10,7,0,0,5,0,8,6,9,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step127477 : Forces 13 101 11 [1,3,0,7,10,0,5,0,8,6,9,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step127478 : Forces 13 101 11 [1,3,0,7,0,10,5,0,8,6,9,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step127479 : Forces 13 101 11 [1,3,0,7,0,0,5,10,8,6,9,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step70116 : Forces 13 101 10 [1,3,0,7,0,0,5,0,8,6,9,2] [] Required := by
  refine splitGap ?_ step127475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127476⟩, True.intro⟩, step127477⟩, step127478⟩, True.intro⟩, step127479⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32733 : Forces 13 101 9 [1,3,0,7,0,0,5,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step70111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70112⟩, True.intro⟩, step70113⟩, step70114⟩, True.intro⟩, step70115⟩, True.intro⟩, True.intro⟩, step70116⟩, True.intro⟩
  decide +kernel

theorem step70117 : Forces 13 101 10 [1,3,0,7,0,0,5,0,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step70118 : Forces 13 101 10 [1,3,9,7,0,0,5,0,0,6,8,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step70119 : Forces 13 101 10 [1,3,0,7,9,0,5,0,0,6,8,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step70120 : Forces 13 101 10 [1,3,0,7,0,9,5,0,0,6,8,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step70121 : Forces 13 101 10 [1,3,0,7,0,0,5,9,0,6,8,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step201641 : Forces 13 101 12 [1,3,0,7,0,0,5,0,9,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step201642 : Forces 13 101 12 [1,3,11,7,0,0,5,0,9,6,8,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step292212 : Forces 13 101 13 [1,3,0,7,11,0,5,0,9,6,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step292213 : Forces 13 101 13 [1,3,12,7,11,0,5,0,9,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step292214 : Forces 13 101 13 [1,3,0,7,11,12,5,0,9,6,8,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step292215 : Forces 13 101 13 [1,3,0,7,11,0,5,12,9,6,8,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step201643 : Forces 13 101 12 [1,3,0,7,11,0,5,0,9,6,8,2] [] Required := by
  refine splitGap ?_ step292212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292213⟩, True.intro⟩, True.intro⟩, step292214⟩, True.intro⟩, step292215⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201644 : Forces 13 101 12 [1,3,0,7,0,11,5,0,9,6,8,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step201645 : Forces 13 101 12 [1,3,0,7,0,0,5,11,9,6,8,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step127480 : Forces 13 101 11 [1,3,0,7,0,0,5,0,9,6,8,2] [] Required := by
  refine splitGap ?_ step201641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201642⟩, True.intro⟩, step201643⟩, step201644⟩, True.intro⟩, step201645⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70122 : Forces 13 101 10 [1,3,0,7,0,0,5,0,9,6,8,2] [] Required := by
  refine advance 10 12 ?_ step127480
  decide +kernel

theorem step32734 : Forces 13 101 9 [1,3,0,7,0,0,5,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step70117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70118⟩, True.intro⟩, step70119⟩, step70120⟩, True.intro⟩, step70121⟩, step70122⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14557 : Forces 13 101 8 [1,3,0,7,0,0,5,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step32728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32729⟩, True.intro⟩, step32730⟩, step32731⟩, True.intro⟩, step32732⟩, step32733⟩, True.intro⟩, step32734⟩, True.intro⟩
  decide +kernel

end Pure13L101
