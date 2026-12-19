import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42160 : Forces 13 101 9 [1,0,7,4,0,0,6,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a2394814a3162882),(1,p 0x32ca64a0e44f18a4122082),(1,p 0x329a6420e3cd14a40e1882)] ?_
  decide +kernel

theorem step42161 : Forces 13 101 9 [1,8,7,4,0,0,6,0,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xcb299283913c52902946),(1,p 0xcaa99283913c52902946)] ?_
  decide +kernel

theorem step42162 : Forces 13 101 9 [1,0,7,4,8,0,6,0,0,0,3,2] [] Required := by
  refine priced 10002 [(490,p 0x32cb25a0e44831439881cc3162882),(686,p 0x32ca64a0e447314318818c3162882),(99,p 0xcae990838f18c5122082)] ?_
  decide +kernel

theorem step87179 : Forces 13 101 10 [1,0,7,4,0,8,6,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step87180 : Forces 13 101 10 [1,9,7,4,0,8,6,0,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x6594c941c420c3c62902946),(1,p 0x32aa6420e21061a3148),(1,p 0x264210)] ?_
  decide +kernel

theorem step87181 : Forces 13 101 10 [1,0,7,4,9,8,6,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step148967 : Forces 13 101 11 [1,0,7,4,0,8,6,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step148968 : Forces 13 101 11 [1,10,7,4,0,8,6,9,0,0,3,2] [] Required := by
  refine collision 0 2 2 4 11 ?_
  decide +kernel

theorem step148969 : Forces 13 101 11 [1,0,7,4,10,8,6,9,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step148970 : Forces 13 101 11 [1,0,7,4,0,8,6,9,10,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step148971 : Forces 13 101 11 [1,0,7,4,0,8,6,9,0,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step87182 : Forces 13 101 10 [1,0,7,4,0,8,6,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step148967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148968⟩, True.intro⟩, True.intro⟩, step148969⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148970⟩, step148971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87183 : Forces 13 101 10 [1,0,7,4,0,8,6,0,9,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step87184 : Forces 13 101 10 [1,0,7,4,0,8,6,0,0,9,3,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step42163 : Forces 13 101 9 [1,0,7,4,0,8,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step87179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87180⟩, True.intro⟩, True.intro⟩, step87181⟩, True.intro⟩, True.intro⟩, step87182⟩, step87183⟩, step87184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87185 : Forces 13 101 10 [1,0,7,4,0,0,6,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step87186 : Forces 13 101 10 [1,9,7,4,0,0,6,8,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step87187 : Forces 13 101 10 [1,0,7,4,9,0,6,8,0,0,3,2] [] Required := by
  refine priced 9999 [(625,p 0x1964c4a0624e4c831441881cc3162882),(208,p 0x653252812938f18c5122082),(625,p 0x32992940f18c5122082)] ?_
  decide +kernel

theorem step148972 : Forces 13 101 11 [1,0,7,4,0,9,6,8,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step148973 : Forces 13 101 11 [1,10,7,4,0,9,6,8,0,0,3,2] [] Required := by
  refine collision 0 2 2 4 11 ?_
  decide +kernel

theorem step148974 : Forces 13 101 11 [1,0,7,4,10,9,6,8,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step320295 : Forces 13 101 13 [1,0,7,4,0,9,6,8,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step320296 : Forces 13 101 13 [1,12,7,4,0,9,6,8,10,0,3,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step320297 : Forces 13 101 13 [1,0,7,4,12,9,6,8,10,0,3,2] [] Required := by
  refine collision 2 5 5 8 23 ?_
  decide +kernel

theorem step320298 : Forces 13 101 13 [1,0,7,4,0,9,6,8,10,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step227146 : Forces 13 101 12 [1,0,7,4,0,9,6,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step320295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step320296⟩, True.intro⟩, True.intro⟩, step320297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148975 : Forces 13 101 11 [1,0,7,4,0,9,6,8,10,0,3,2] [] Required := by
  refine advance 2 4 ?_ step227146
  decide +kernel

theorem step148976 : Forces 13 101 11 [1,0,7,4,0,9,6,8,0,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step87188 : Forces 13 101 10 [1,0,7,4,0,9,6,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step148972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148973⟩, True.intro⟩, True.intro⟩, step148974⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148975⟩, step148976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148977 : Forces 13 101 11 [1,0,7,4,0,0,6,8,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a2394814a3162882),(1,p 0x32629244f18a4122082),(1,p 0x62943cd14a40e1882)] ?_
  decide +kernel

theorem step148978 : Forces 13 101 11 [1,10,7,4,0,0,6,8,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step148979 : Forces 13 101 11 [1,0,7,4,10,0,6,8,9,0,3,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step320299 : Forces 13 101 13 [1,0,7,4,0,10,6,8,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step320300 : Forces 13 101 13 [1,12,7,4,0,10,6,8,9,0,3,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step320301 : Forces 13 101 13 [1,0,7,4,12,10,6,8,9,0,3,2] [] Required := by
  refine collision 2 5 6 9 23 ?_
  decide +kernel

theorem step320302 : Forces 13 101 13 [1,0,7,4,0,10,6,8,9,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step227147 : Forces 13 101 12 [1,0,7,4,0,10,6,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step320299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step320300⟩, True.intro⟩, True.intro⟩, step320301⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148980 : Forces 13 101 11 [1,0,7,4,0,10,6,8,9,0,3,2] [] Required := by
  refine advance 2 4 ?_ step227147
  decide +kernel

theorem step148981 : Forces 13 101 11 [1,0,7,4,0,0,6,8,9,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x9a2394814a3162882),(1,p 0x44f18a4122082),(1,p 0x3cd14a40e1882)] ?_
  decide +kernel

theorem step87189 : Forces 13 101 10 [1,0,7,4,0,0,6,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step148977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148978⟩, True.intro⟩, True.intro⟩, step148979⟩, step148980⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87190 : Forces 13 101 10 [1,0,7,4,0,0,6,8,0,9,3,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step42164 : Forces 13 101 9 [1,0,7,4,0,0,6,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step87185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87186⟩, True.intro⟩, True.intro⟩, step87187⟩, step87188⟩, True.intro⟩, True.intro⟩, step87189⟩, step87190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87191 : Forces 13 101 10 [1,0,7,4,0,0,6,0,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a2394814a3162882),(1,p 0x193149264a0e44f18a4122082),(1,p 0x314a26420e3cd14a40e1882)] ?_
  decide +kernel

theorem step87192 : Forces 13 101 10 [1,9,7,4,0,0,6,0,8,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x64c52499283933c62902946),(1,p 0x64a524992838f3452902946)] ?_
  decide +kernel

theorem step87193 : Forces 13 101 10 [1,0,7,4,9,0,6,0,8,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x19314932520e4c8314398818c3162882),(1,p 0xc98a493250722398a18c4162882)] ?_
  decide +kernel

theorem step87194 : Forces 13 101 10 [1,0,7,4,0,9,6,0,8,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step148982 : Forces 13 101 11 [1,0,7,4,0,0,6,9,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a2394814a3162882),(1,p 0x32629244f18a4122082),(1,p 0x62943cd14a40e1882)] ?_
  decide +kernel

theorem step148983 : Forces 13 101 11 [1,10,7,4,0,0,6,9,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step148984 : Forces 13 101 11 [1,0,7,4,10,0,6,9,8,0,3,2] [] Required := by
  refine priced 10000 [(882,p 0xc98a48c520528e4c8314398818c3162882),(294,p 0xc94a48f18c5122082),(295,p 0x18c60e1882)] ?_
  decide +kernel

theorem step148985 : Forces 13 101 11 [1,0,7,4,0,10,6,9,8,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step148986 : Forces 13 101 11 [1,0,7,4,0,0,6,9,8,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step87195 : Forces 13 101 10 [1,0,7,4,0,0,6,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step148982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148983⟩, True.intro⟩, True.intro⟩, step148984⟩, step148985⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87196 : Forces 13 101 10 [1,0,7,4,0,0,6,0,8,9,3,2] [] Required := by
  refine priced 10001 [(182,p 0x64c41ca9e39481ca3162882),(182,p 0x64a41c89e394818a3122082),(272,p 0x54941c89e394818a3122082),(1455,p 0x26420e3cd14a40e1882)] ?_
  decide +kernel

theorem step42165 : Forces 13 101 9 [1,0,7,4,0,0,6,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step87191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87192⟩, True.intro⟩, True.intro⟩, step87193⟩, step87194⟩, True.intro⟩, step87195⟩, True.intro⟩, step87196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42166 : Forces 13 101 9 [1,0,7,4,0,0,6,0,0,8,3,2] [] Required := by
  refine collision 2 4 9 11 11 ?_
  decide +kernel

theorem step19100 : Forces 13 101 8 [1,0,7,4,0,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step42160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42161⟩, True.intro⟩, True.intro⟩, step42162⟩, step42163⟩, True.intro⟩, step42164⟩, step42165⟩, step42166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42167 : Forces 13 101 9 [1,0,0,4,7,0,6,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c99062873105962882),(1,p 0x6594c941c88e62863104922082),(1,p 0x329a6420e3c631438e1882)] ?_
  decide +kernel

theorem step148987 : Forces 13 101 11 [1,8,0,4,7,0,6,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step148988 : Forces 13 101 11 [1,8,10,4,7,0,6,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step320303 : Forces 13 101 13 [1,8,0,4,7,10,6,0,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step320304 : Forces 13 101 13 [1,8,12,4,7,10,6,0,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step388623 : Forces 13 101 14 [1,8,0,4,7,10,6,12,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step388624 : Forces 13 101 14 [1,8,13,4,7,10,6,12,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step425123 : Forces 13 101 15 [1,8,0,4,7,10,6,12,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425124 : Forces 13 101 15 [1,8,14,4,7,10,6,12,13,0,3,2] [] Required := by
  refine collision 2 5 7 9 25 ?_
  decide +kernel

theorem step425125 : Forces 13 101 15 [1,8,0,4,7,10,6,12,13,14,3,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step388625 : Forces 13 101 14 [1,8,0,4,7,10,6,12,13,0,3,2] [] Required := by
  refine splitGap ?_ step425123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425124⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388626 : Forces 13 101 14 [1,8,0,4,7,10,6,12,0,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step320305 : Forces 13 101 13 [1,8,0,4,7,10,6,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step388623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388624⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388625⟩, step388626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388627 : Forces 13 101 14 [1,8,0,4,7,10,6,0,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step388628 : Forces 13 101 14 [1,8,13,4,7,10,6,0,12,0,3,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step425126 : Forces 13 101 15 [1,8,0,4,7,10,6,13,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425127 : Forces 13 101 15 [1,8,14,4,7,10,6,13,12,0,3,2] [] Required := by
  refine collision 2 5 7 9 25 ?_
  decide +kernel

theorem step425128 : Forces 13 101 15 [1,8,0,4,7,10,6,13,12,14,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step388629 : Forces 13 101 14 [1,8,0,4,7,10,6,13,12,0,3,2] [] Required := by
  refine splitGap ?_ step425126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425127⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388630 : Forces 13 101 14 [1,8,0,4,7,10,6,0,12,13,3,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step320306 : Forces 13 101 13 [1,8,0,4,7,10,6,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step388627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388628⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388629⟩, True.intro⟩, step388630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320307 : Forces 13 101 13 [1,8,0,4,7,10,6,0,0,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step227148 : Forces 13 101 12 [1,8,0,4,7,10,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step320303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320304⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320305⟩, step320306⟩, step320307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148989 : Forces 13 101 11 [1,8,0,4,7,10,6,0,0,0,3,2] [] Required := by
  refine advance 3 5 ?_ step227148
  decide +kernel

theorem step320308 : Forces 13 101 13 [1,8,0,4,7,0,6,10,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step320309 : Forces 13 101 13 [1,8,12,4,7,0,6,10,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step388631 : Forces 13 101 14 [1,8,0,4,7,12,6,10,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step388632 : Forces 13 101 14 [1,8,13,4,7,12,6,10,0,0,3,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step388633 : Forces 13 101 14 [1,8,0,4,7,12,6,10,13,0,3,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step388634 : Forces 13 101 14 [1,8,0,4,7,12,6,10,0,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step320310 : Forces 13 101 13 [1,8,0,4,7,12,6,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step388631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388632⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388633⟩, step388634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388635 : Forces 13 101 14 [1,8,0,4,7,0,6,10,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step388636 : Forces 13 101 14 [1,8,13,4,7,0,6,10,12,0,3,2] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step425129 : Forces 13 101 15 [1,8,0,4,7,13,6,10,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425130 : Forces 13 101 15 [1,8,14,4,7,13,6,10,12,0,3,2] [] Required := by
  refine collision 1 3 7 9 22 ?_
  decide +kernel

theorem step425131 : Forces 13 101 15 [1,8,0,4,7,13,6,10,12,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step388637 : Forces 13 101 14 [1,8,0,4,7,13,6,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step425129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425130⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388638 : Forces 13 101 14 [1,8,0,4,7,0,6,10,12,13,3,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step320311 : Forces 13 101 13 [1,8,0,4,7,0,6,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step388635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388636⟩, True.intro⟩, True.intro⟩, step388637⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388639 : Forces 13 101 14 [1,8,0,4,7,0,6,10,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step388640 : Forces 13 101 14 [1,8,13,4,7,0,6,10,0,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step425132 : Forces 13 101 15 [1,8,0,4,7,13,6,10,0,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step425133 : Forces 13 101 15 [1,8,14,4,7,13,6,10,0,12,3,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step425134 : Forces 13 101 15 [1,8,0,4,7,13,6,10,14,12,3,2] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step388641 : Forces 13 101 14 [1,8,0,4,7,13,6,10,0,12,3,2] [] Required := by
  refine splitGap ?_ step425132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425134⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425135 : Forces 13 101 15 [1,8,0,4,7,0,6,10,13,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step425136 : Forces 13 101 15 [1,8,14,4,7,0,6,10,13,12,3,2] [] Required := by
  refine collision 2 5 8 10 25 ?_
  decide +kernel

theorem step425137 : Forces 13 101 15 [1,8,0,4,7,14,6,10,13,12,3,2] [] Required := by
  refine collision 5 8 8 12 30 ?_
  decide +kernel

theorem step388642 : Forces 13 101 14 [1,8,0,4,7,0,6,10,13,12,3,2] [] Required := by
  refine splitGap ?_ step425135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425136⟩, True.intro⟩, True.intro⟩, step425137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320312 : Forces 13 101 13 [1,8,0,4,7,0,6,10,0,12,3,2] [] Required := by
  refine splitGap ?_ step388639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388640⟩, True.intro⟩, True.intro⟩, step388641⟩, True.intro⟩, True.intro⟩, step388642⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227149 : Forces 13 101 12 [1,8,0,4,7,0,6,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step320308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320309⟩, True.intro⟩, True.intro⟩, step320310⟩, True.intro⟩, True.intro⟩, step320311⟩, step320312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148990 : Forces 13 101 11 [1,8,0,4,7,0,6,10,0,0,3,2] [] Required := by
  refine advance 3 5 ?_ step227149
  decide +kernel

theorem step320313 : Forces 13 101 13 [1,8,0,4,7,0,6,0,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step320314 : Forces 13 101 13 [1,8,12,4,7,0,6,0,10,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step388643 : Forces 13 101 14 [1,8,0,4,7,12,6,0,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step388644 : Forces 13 101 14 [1,8,13,4,7,12,6,0,10,0,3,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step388645 : Forces 13 101 14 [1,8,0,4,7,12,6,13,10,0,3,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step388646 : Forces 13 101 14 [1,8,0,4,7,12,6,0,10,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step320315 : Forces 13 101 13 [1,8,0,4,7,12,6,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step388643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388644⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388645⟩, True.intro⟩, step388646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388647 : Forces 13 101 14 [1,8,0,4,7,0,6,12,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step388648 : Forces 13 101 14 [1,8,13,4,7,0,6,12,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step425138 : Forces 13 101 15 [1,8,0,4,7,13,6,12,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425139 : Forces 13 101 15 [1,8,14,4,7,13,6,12,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 22 ?_
  decide +kernel

theorem step425140 : Forces 13 101 15 [1,8,0,4,7,13,6,12,10,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step388649 : Forces 13 101 14 [1,8,0,4,7,13,6,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step425138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425139⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388650 : Forces 13 101 14 [1,8,0,4,7,0,6,12,10,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step320316 : Forces 13 101 13 [1,8,0,4,7,0,6,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step388647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388648⟩, True.intro⟩, True.intro⟩, step388649⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388651 : Forces 13 101 14 [1,8,0,4,7,0,6,0,10,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step388652 : Forces 13 101 14 [1,8,13,4,7,0,6,0,10,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step425141 : Forces 13 101 15 [1,8,0,4,7,13,6,0,10,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step425142 : Forces 13 101 15 [1,8,14,4,7,13,6,0,10,12,3,2] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step425143 : Forces 13 101 15 [1,8,0,4,7,13,6,14,10,12,3,2] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step388653 : Forces 13 101 14 [1,8,0,4,7,13,6,0,10,12,3,2] [] Required := by
  refine splitGap ?_ step425141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425142⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425143⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425144 : Forces 13 101 15 [1,8,0,4,7,0,6,13,10,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step425145 : Forces 13 101 15 [1,8,14,4,7,0,6,13,10,12,3,2] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step425146 : Forces 13 101 15 [1,8,0,4,7,14,6,13,10,12,3,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step388654 : Forces 13 101 14 [1,8,0,4,7,0,6,13,10,12,3,2] [] Required := by
  refine splitGap ?_ step425144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425145⟩, True.intro⟩, True.intro⟩, step425146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320317 : Forces 13 101 13 [1,8,0,4,7,0,6,0,10,12,3,2] [] Required := by
  refine splitGap ?_ step388651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388652⟩, True.intro⟩, True.intro⟩, step388653⟩, True.intro⟩, step388654⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227150 : Forces 13 101 12 [1,8,0,4,7,0,6,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step320313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320314⟩, True.intro⟩, True.intro⟩, step320315⟩, True.intro⟩, step320316⟩, True.intro⟩, step320317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148991 : Forces 13 101 11 [1,8,0,4,7,0,6,0,10,0,3,2] [] Required := by
  refine advance 3 5 ?_ step227150
  decide +kernel

theorem step320318 : Forces 13 101 13 [1,8,0,4,7,0,6,0,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step320319 : Forces 13 101 13 [1,8,12,4,7,0,6,0,0,10,3,2] [] Required := by
  refine priced 6 [(1,p 0xca64a0e4473143188)] ?_
  decide +kernel

theorem step320320 : Forces 13 101 13 [1,8,0,4,7,12,6,0,0,10,3,2] [] Required := by
  refine priced 8 [(1,p 0x194c841c420c2c418820c2),(1,p 0x1344841c18c6),(2,p 0x264210)] ?_
  decide +kernel

theorem step425147 : Forces 13 101 15 [1,8,0,4,7,0,6,12,0,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step425148 : Forces 13 101 15 [1,8,14,4,7,0,6,12,0,10,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step448459 : Forces 13 101 17 [1,8,0,4,7,14,6,12,0,10,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448460 : Forces 13 101 17 [1,8,16,4,7,14,6,12,0,10,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step448461 : Forces 13 101 17 [1,8,0,4,7,14,6,12,16,10,3,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step441805 : Forces 13 101 16 [1,8,0,4,7,14,6,12,0,10,3,2] [] Required := by
  refine splitGap ?_ step448459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448460⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448461⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425149 : Forces 13 101 15 [1,8,0,4,7,14,6,12,0,10,3,2] [] Required := by
  refine advance 9 12 ?_ step441805
  decide +kernel

theorem step448462 : Forces 13 101 17 [1,8,0,4,7,0,6,12,14,10,3,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step448463 : Forces 13 101 17 [1,8,16,4,7,0,6,12,14,10,3,2] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step448464 : Forces 13 101 17 [1,8,0,4,7,16,6,12,14,10,3,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step441806 : Forces 13 101 16 [1,8,0,4,7,0,6,12,14,10,3,2] [] Required := by
  refine splitGap ?_ step448462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448463⟩, True.intro⟩, True.intro⟩, step448464⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425150 : Forces 13 101 15 [1,8,0,4,7,0,6,12,14,10,3,2] [] Required := by
  refine advance 9 12 ?_ step441806
  decide +kernel

theorem step388655 : Forces 13 101 14 [1,8,0,4,7,0,6,12,0,10,3,2] [] Required := by
  refine splitGap ?_ step425147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425148⟩, True.intro⟩, True.intro⟩, step425149⟩, True.intro⟩, True.intro⟩, step425150⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320321 : Forces 13 101 13 [1,8,0,4,7,0,6,12,0,10,3,2] [] Required := by
  refine advance 9 11 ?_ step388655
  decide +kernel

theorem step425151 : Forces 13 101 15 [1,8,0,4,7,0,6,0,12,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step425152 : Forces 13 101 15 [1,8,14,4,7,0,6,0,12,10,3,2] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step425153 : Forces 13 101 15 [1,8,0,4,7,14,6,0,12,10,3,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step448465 : Forces 13 101 17 [1,8,0,4,7,0,6,14,12,10,3,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step448466 : Forces 13 101 17 [1,8,16,4,7,0,6,14,12,10,3,2] [] Required := by
  refine collision 2 5 8 12 27 ?_
  decide +kernel

theorem step448467 : Forces 13 101 17 [1,8,0,4,7,16,6,14,12,10,3,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step441807 : Forces 13 101 16 [1,8,0,4,7,0,6,14,12,10,3,2] [] Required := by
  refine splitGap ?_ step448465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448466⟩, True.intro⟩, True.intro⟩, step448467⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425154 : Forces 13 101 15 [1,8,0,4,7,0,6,14,12,10,3,2] [] Required := by
  refine advance 9 12 ?_ step441807
  decide +kernel

theorem step388656 : Forces 13 101 14 [1,8,0,4,7,0,6,0,12,10,3,2] [] Required := by
  refine splitGap ?_ step425151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425152⟩, True.intro⟩, True.intro⟩, step425153⟩, True.intro⟩, step425154⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320322 : Forces 13 101 13 [1,8,0,4,7,0,6,0,12,10,3,2] [] Required := by
  refine advance 9 11 ?_ step388656
  decide +kernel

theorem step227151 : Forces 13 101 12 [1,8,0,4,7,0,6,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step320318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320319⟩, True.intro⟩, True.intro⟩, step320320⟩, True.intro⟩, step320321⟩, step320322⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148992 : Forces 13 101 11 [1,8,0,4,7,0,6,0,0,10,3,2] [] Required := by
  refine advance 3 5 ?_ step227151
  decide +kernel

theorem step87197 : Forces 13 101 10 [1,8,0,4,7,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step148987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148988⟩, True.intro⟩, True.intro⟩, step148989⟩, True.intro⟩, step148990⟩, step148991⟩, step148992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42168 : Forces 13 101 9 [1,8,0,4,7,0,6,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step87197
  decide +kernel

theorem step42169 : Forces 13 101 9 [1,0,8,4,7,0,6,0,0,0,3,2] [] Required := by
  refine priced 10002 [(490,p 0x32cb25a0e44831439881cc3162882),(686,p 0x32ca64a0e447314318818c3162882),(99,p 0xcae990838f18c5122082)] ?_
  decide +kernel

theorem step42170 : Forces 13 101 9 [1,0,0,4,7,8,6,0,0,0,3,2] [] Required := by
  refine priced 10001 [(255,p 0x32cb2620e290612828941079e3882),(63,p 0x32caa4a0e25061082884106962882),(733,p 0xcb299283884185922082),(414,p 0x65344841c38a1082),(605,p 0x55321080a1082)] ?_
  decide +kernel

theorem step87198 : Forces 13 101 10 [1,0,0,4,7,0,6,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c99062873105962882),(1,p 0x32c92940949c88e62863104922082),(1,p 0xca64a503c631438e1882)] ?_
  decide +kernel

theorem step320323 : Forces 13 101 13 [1,9,0,4,7,0,6,8,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step320324 : Forces 13 101 13 [1,9,12,4,7,0,6,8,0,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x1964a4a04a4e4473143988)] ?_
  decide +kernel

theorem step320325 : Forces 13 101 13 [1,9,0,4,7,12,6,8,0,0,3,2] [] Required := by
  refine priced 10001 [(667,p 0x32c98940a49c4a4c34518828c2),(333,p 0x1964b4a04a4e34518828c2)] ?_
  decide +kernel

theorem step388657 : Forces 13 101 14 [1,9,0,4,7,0,6,8,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step388658 : Forces 13 101 14 [1,9,13,4,7,0,6,8,12,0,3,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step388659 : Forces 13 101 14 [1,9,0,4,7,13,6,8,12,0,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step388660 : Forces 13 101 14 [1,9,0,4,7,0,6,8,12,13,3,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step320326 : Forces 13 101 13 [1,9,0,4,7,0,6,8,12,0,3,2] [] Required := by
  refine splitGap ?_ step388657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388658⟩, True.intro⟩, True.intro⟩, step388659⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388661 : Forces 13 101 14 [1,9,0,4,7,0,6,8,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step388662 : Forces 13 101 14 [1,9,13,4,7,0,6,8,0,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step448468 : Forces 13 101 17 [1,9,0,4,7,13,6,8,0,12,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448469 : Forces 13 101 17 [1,9,16,4,7,13,6,8,0,12,3,2] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step448470 : Forces 13 101 17 [1,9,0,4,7,13,6,8,16,12,3,2] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step441808 : Forces 13 101 16 [1,9,0,4,7,13,6,8,0,12,3,2] [] Required := by
  refine splitGap ?_ step448468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448470⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425155 : Forces 13 101 15 [1,9,0,4,7,13,6,8,0,12,3,2] [] Required := by
  refine advance 9 11 ?_ step441808
  decide +kernel

theorem step388663 : Forces 13 101 14 [1,9,0,4,7,13,6,8,0,12,3,2] [] Required := by
  refine advance 6 8 ?_ step425155
  decide +kernel

theorem step388664 : Forces 13 101 14 [1,9,0,4,7,0,6,8,13,12,3,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step320327 : Forces 13 101 13 [1,9,0,4,7,0,6,8,0,12,3,2] [] Required := by
  refine splitGap ?_ step388661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388662⟩, True.intro⟩, True.intro⟩, step388663⟩, True.intro⟩, True.intro⟩, step388664⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227152 : Forces 13 101 12 [1,9,0,4,7,0,6,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step320323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320324⟩, True.intro⟩, True.intro⟩, step320325⟩, True.intro⟩, True.intro⟩, step320326⟩, step320327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148993 : Forces 13 101 11 [1,9,0,4,7,0,6,8,0,0,3,2] [] Required := by
  refine advance 3 5 ?_ step227152
  decide +kernel

theorem step87199 : Forces 13 101 10 [1,9,0,4,7,0,6,8,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step148993
  decide +kernel

theorem step87200 : Forces 13 101 10 [1,0,9,4,7,0,6,8,0,0,3,2] [] Required := by
  refine priced 9999 [(625,p 0x1964c4a0624e4c831441881cc3162882),(208,p 0x653252812938f18c5122082),(625,p 0x32992940f18c5122082)] ?_
  decide +kernel

theorem step87201 : Forces 13 101 10 [1,0,0,4,7,9,6,8,0,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0xcb26250312712930949479a3082),(666,p 0x6494a448a1082)] ?_
  decide +kernel

theorem step87202 : Forces 13 101 10 [1,0,0,4,7,0,6,8,9,0,3,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98a48c52099062873105962882),(556,p 0xa1082)] ?_
  decide +kernel

theorem step87203 : Forces 13 101 10 [1,0,0,4,7,0,6,8,0,9,3,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step42171 : Forces 13 101 9 [1,0,0,4,7,0,6,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step87198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87199⟩, step87200⟩, True.intro⟩, True.intro⟩, step87201⟩, True.intro⟩, True.intro⟩, step87202⟩, step87203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87204 : Forces 13 101 10 [1,0,0,4,7,0,6,0,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step320328 : Forces 13 101 13 [1,9,0,4,7,0,6,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step320329 : Forces 13 101 13 [1,9,12,4,7,0,6,0,8,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step388665 : Forces 13 101 14 [1,9,0,4,7,12,6,0,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step388666 : Forces 13 101 14 [1,9,13,4,7,12,6,0,8,0,3,2] [] Required := by
  refine collision 0 3 3 6 23 ?_
  decide +kernel

theorem step388667 : Forces 13 101 14 [1,9,0,4,7,12,6,13,8,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step388668 : Forces 13 101 14 [1,9,0,4,7,12,6,0,8,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step320330 : Forces 13 101 13 [1,9,0,4,7,12,6,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step388665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388666⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388667⟩, True.intro⟩, step388668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388669 : Forces 13 101 14 [1,9,0,4,7,0,6,12,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step388670 : Forces 13 101 14 [1,9,13,4,7,0,6,12,8,0,3,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step388671 : Forces 13 101 14 [1,9,0,4,7,13,6,12,8,0,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step388672 : Forces 13 101 14 [1,9,0,4,7,0,6,12,8,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step320331 : Forces 13 101 13 [1,9,0,4,7,0,6,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step388669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388670⟩, True.intro⟩, True.intro⟩, step388671⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388673 : Forces 13 101 14 [1,9,0,4,7,0,6,0,8,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step388674 : Forces 13 101 14 [1,9,13,4,7,0,6,0,8,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step388675 : Forces 13 101 14 [1,9,0,4,7,13,6,0,8,12,3,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step388676 : Forces 13 101 14 [1,9,0,4,7,0,6,13,8,12,3,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step320332 : Forces 13 101 13 [1,9,0,4,7,0,6,0,8,12,3,2] [] Required := by
  refine splitGap ?_ step388673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388674⟩, True.intro⟩, True.intro⟩, step388675⟩, True.intro⟩, step388676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227153 : Forces 13 101 12 [1,9,0,4,7,0,6,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step320328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320329⟩, True.intro⟩, True.intro⟩, step320330⟩, True.intro⟩, step320331⟩, True.intro⟩, step320332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148994 : Forces 13 101 11 [1,9,0,4,7,0,6,0,8,0,3,2] [] Required := by
  refine advance 3 5 ?_ step227153
  decide +kernel

theorem step87205 : Forces 13 101 10 [1,9,0,4,7,0,6,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step148994
  decide +kernel

theorem step87206 : Forces 13 101 10 [1,0,9,4,7,0,6,0,8,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x19314932520e4c8314398818c3162882),(1,p 0xc98a493250722398a18c4162882)] ?_
  decide +kernel

theorem step87207 : Forces 13 101 10 [1,0,0,4,7,9,6,0,8,0,3,2] [] Required := by
  refine priced 200 [(5,p 0x19314932620e310614828941079a3082),(19,p 0x64c52499283884185922082),(1,p 0x64c524992838841848a1082),(17,p 0xa1082)] ?_
  decide +kernel

theorem step87208 : Forces 13 101 10 [1,0,0,4,7,0,6,9,8,0,3,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98a48c52099062873105962882),(556,p 0xa1082)] ?_
  decide +kernel

theorem step87209 : Forces 13 101 10 [1,0,0,4,7,0,6,0,8,9,3,2] [] Required := by
  refine priced 10 [(1,p 0x5c941c78e62873105922082),(1,p 0x26420e3c631448a1082),(1,p 0x10840631838a1082)] ?_
  decide +kernel

theorem step42172 : Forces 13 101 9 [1,0,0,4,7,0,6,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step87204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87205⟩, step87206⟩, True.intro⟩, True.intro⟩, step87207⟩, True.intro⟩, step87208⟩, True.intro⟩, step87209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42173 : Forces 13 101 9 [1,0,0,4,7,0,6,0,0,8,3,2] [] Required := by
  refine collision 3 5 9 11 11 ?_
  decide +kernel

theorem step19101 : Forces 13 101 8 [1,0,0,4,7,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step42167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42168⟩, step42169⟩, True.intro⟩, True.intro⟩, step42170⟩, True.intro⟩, step42171⟩, step42172⟩, step42173⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
