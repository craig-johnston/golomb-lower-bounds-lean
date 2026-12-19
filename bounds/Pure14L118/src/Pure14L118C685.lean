import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10026 : Forces 14 118 9 [1,4,0,0,0,0,6,0,3,0,0,7,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524b94839344f34518828c2),(2,p 0x1b6ca524a9283913cd24418820c2),(2,p 0x6ca528990838f3491c318818c2)] ?_
  decide +kernel

theorem step36135 : Forces 14 118 11 [1,4,8,0,0,0,6,0,3,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a278c41852082902),(2,p 0xdb6529254941c89e68841842082102),(2,p 0x3652944c841c79a2108)] ?_
  decide +kernel

theorem step36136 : Forces 14 118 11 [1,4,8,10,0,0,6,0,3,0,0,7,2] [] Required := by
  refine priced 13 [(1,p 0x6db35492a520e4cf1ca40a51852882942),(1,p 0xdae52924c941c89e2948)] ?_
  decide +kernel

theorem step68505 : Forces 14 118 12 [1,4,8,0,10,0,6,0,3,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step68506 : Forces 14 118 12 [1,4,8,11,10,0,6,0,3,0,0,7,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step168697 : Forces 14 118 15 [1,4,8,0,10,11,6,0,3,0,0,7,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step168698 : Forces 14 118 15 [1,4,8,14,10,11,6,0,3,0,0,7,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step168699 : Forces 14 118 15 [1,4,8,0,10,11,6,14,3,0,0,7,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step168700 : Forces 14 118 15 [1,4,8,0,10,11,6,0,3,14,0,7,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step168701 : Forces 14 118 15 [1,4,8,0,10,11,6,0,3,0,14,7,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step151155 : Forces 14 118 14 [1,4,8,0,10,11,6,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step168697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168698⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168699⟩, True.intro⟩, step168700⟩, step168701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114869 : Forces 14 118 13 [1,4,8,0,10,11,6,0,3,0,0,7,2] [] Required := by
  refine advance 0 3 ?_ step151155
  decide +kernel

theorem step68507 : Forces 14 118 12 [1,4,8,0,10,11,6,0,3,0,0,7,2] [] Required := by
  refine advance 1 3 ?_ step114869
  decide +kernel

theorem step68508 : Forces 14 118 12 [1,4,8,0,10,0,6,11,3,0,0,7,2] [] Required := by
  refine priced 10003 [(667,p 0x36d98a48a520528e4c731458a41852082902),(1333,p 0x36a94a48f18c5162106),(667,p 0xbaa52923c63142108)] ?_
  decide +kernel

theorem step68509 : Forces 14 118 12 [1,4,8,0,10,0,6,0,3,11,0,7,2] [] Required := by
  refine priced 10000 [(1111,p 0x366ad435692a520e4c731468a41852082902),(556,p 0x9420318c)] ?_
  decide +kernel

theorem step68510 : Forces 14 118 12 [1,4,8,0,10,0,6,0,3,0,11,7,2] [] Required := by
  refine priced 10002 [(385,p 0x1b35492a520e4c731468a41852082902),(1153,p 0x172d49264a0e3c731458841842082102),(770,p 0x15294926420e3c63142108),(384,p 0x318c)] ?_
  decide +kernel

theorem step36137 : Forces 14 118 11 [1,4,8,0,10,0,6,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step68505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68506⟩, True.intro⟩, step68507⟩, True.intro⟩, step68508⟩, True.intro⟩, step68509⟩, step68510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68511 : Forces 14 118 12 [1,4,8,0,0,10,6,0,3,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step68512 : Forces 14 118 12 [1,4,8,11,0,10,6,0,3,0,0,7,2] [] Required := by
  refine priced 9999 [(182,p 0x36d9aa49729071283111ca40c51862883142),(182,p 0x36d9aa49729071283111ca40c51852882942),(181,p 0x36d9aa495290712830f1ca40c51852882942),(122,p 0xdb66a9254a41c4a0c3c62902946),(181,p 0xdb66a9254941c4a0c3c62902946),(667,p 0x36a94a49325071a2948)] ?_
  decide +kernel

theorem step168702 : Forces 14 118 15 [1,4,8,0,11,10,6,0,3,0,0,7,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step168703 : Forces 14 118 15 [1,4,8,14,11,10,6,0,3,0,0,7,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step168704 : Forces 14 118 15 [1,4,8,0,11,10,6,14,3,0,0,7,2] [] Required := by
  refine priced 2 [(1,p 0x6552949122106)] ?_
  decide +kernel

theorem step168705 : Forces 14 118 15 [1,4,8,0,11,10,6,0,3,14,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step168706 : Forces 14 118 15 [1,4,8,0,11,10,6,0,3,0,14,7,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step151156 : Forces 14 118 14 [1,4,8,0,11,10,6,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step168702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168703⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168704⟩, True.intro⟩, step168705⟩, step168706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114870 : Forces 14 118 13 [1,4,8,0,11,10,6,0,3,0,0,7,2] [] Required := by
  refine advance 0 3 ?_ step151156
  decide +kernel

theorem step68513 : Forces 14 118 12 [1,4,8,0,11,10,6,0,3,0,0,7,2] [] Required := by
  refine advance 1 3 ?_ step114870
  decide +kernel

theorem step68514 : Forces 14 118 12 [1,4,8,0,0,10,6,11,3,0,0,7,2] [] Required := by
  refine priced 9999 [(526,p 0x36d9aa48d520528e29462678c41862083102),(527,p 0xdae529229481a58841842082102),(526,p 0x1b294a1a2108)] ?_
  decide +kernel

theorem step68515 : Forces 14 118 12 [1,4,8,0,0,10,6,0,3,11,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step68516 : Forces 14 118 12 [1,4,8,0,0,10,6,0,3,0,11,7,2] [] Required := by
  refine priced 10000 [(769,p 0x1b35492a4a0e25061e68a41852082902),(1539,p 0x2a52924c841c6922106),(769,p 0x294a)] ?_
  decide +kernel

theorem step36138 : Forces 14 118 11 [1,4,8,0,0,10,6,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step68511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68512⟩, step68513⟩, True.intro⟩, True.intro⟩, step68514⟩, True.intro⟩, step68515⟩, step68516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36139 : Forces 14 118 11 [1,4,8,0,0,0,6,10,3,0,0,7,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step36140 : Forces 14 118 11 [1,4,8,0,0,0,6,0,3,10,0,7,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step36141 : Forces 14 118 11 [1,4,8,0,0,0,6,0,3,0,10,7,2] [] Required := by
  refine priced 10001 [(1667,p 0x2e5a924c941c79e58841842082102),(1666,p 0xa94a4894207962108)] ?_
  decide +kernel

theorem step19150 : Forces 14 118 10 [1,4,8,0,0,0,6,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step36135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36136⟩, step36137⟩, step36138⟩, True.intro⟩, step36139⟩, True.intro⟩, step36140⟩, step36141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10027 : Forces 14 118 9 [1,4,8,0,0,0,6,0,3,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step19150
  decide +kernel

theorem step36142 : Forces 14 118 11 [1,4,0,8,0,0,6,0,3,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step36143 : Forces 14 118 11 [1,4,10,8,0,0,6,0,3,0,0,7,2] [] Required := by
  refine priced 13 [(1,p 0x6db35492a520e4cf1ca40a51852882942),(1,p 0xdae52924c941c89e2948)] ?_
  decide +kernel

theorem step36144 : Forces 14 118 11 [1,4,0,8,10,0,6,0,3,0,0,7,2] [] Required := by
  refine priced 9999 [(932,p 0x6db35492a520e4c831439882c518828c2),(85,p 0x6d72949264a0e44731439882c418820c2),(169,p 0x36a94a493250722398a24318818c2),(85,p 0x3652944c941c398c24318818c2)] ?_
  decide +kernel

theorem step68517 : Forces 14 118 12 [1,4,0,8,0,10,6,0,3,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step68518 : Forces 14 118 12 [1,4,11,8,0,10,6,0,3,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step68519 : Forces 14 118 12 [1,4,0,8,11,10,6,0,3,0,0,7,2] [] Required := by
  refine priced 10002 [(97,p 0x36d9aa49b2d071483094144a083c718838c2),(97,p 0x36d9aa49729071283094144a083c718838c2),(97,p 0x36d9aa49729071283094144a083c618830c2),(583,p 0x1b6cd524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step68520 : Forces 14 118 12 [1,4,0,8,0,10,6,11,3,0,0,7,2] [] Required := by
  refine priced 9996 [(333,p 0x36d9aa48d5205a8e294626414834618830c2),(1000,p 0xdae5a9229481e314824418820c2)] ?_
  decide +kernel

theorem step68521 : Forces 14 118 12 [1,4,0,8,0,10,6,0,3,11,0,7,2] [] Required := by
  refine priced 10000 [(847,p 0x366ad435692e520e250622394834518828c2),(170,p 0x366ad435692a520e25061a314824418820c2)] ?_
  decide +kernel

theorem step114871 : Forces 14 118 13 [1,4,0,8,0,10,6,0,3,0,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step114872 : Forces 14 118 13 [1,4,12,8,0,10,6,0,3,0,11,7,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step114873 : Forces 14 118 13 [1,4,0,8,12,10,6,0,3,0,11,7,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step114874 : Forces 14 118 13 [1,4,0,8,0,10,6,12,3,0,11,7,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step114875 : Forces 14 118 13 [1,4,0,8,0,10,6,0,3,12,11,7,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step68522 : Forces 14 118 12 [1,4,0,8,0,10,6,0,3,0,11,7,2] [] Required := by
  refine splitGap ?_ step114871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114872⟩, True.intro⟩, step114873⟩, True.intro⟩, True.intro⟩, step114874⟩, True.intro⟩, step114875⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36145 : Forces 14 118 11 [1,4,0,8,0,10,6,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step68517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68518⟩, True.intro⟩, step68519⟩, True.intro⟩, True.intro⟩, step68520⟩, True.intro⟩, step68521⟩, step68522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36146 : Forces 14 118 11 [1,4,0,8,0,0,6,10,3,0,0,7,2] [] Required := by
  refine priced 10002 [(171,p 0x6db35491aa40b51caa6494834618830c2),(598,p 0x6db354916a40a51c9a239482c518828c2),(428,p 0x1b54a52489a294824418820c2),(171,p 0xb5ac318c)] ?_
  decide +kernel

theorem step36147 : Forces 14 118 11 [1,4,0,8,0,0,6,0,3,10,0,7,2] [] Required := by
  refine priced 1667 [(145,p 0x6cd5a86ad25ca41c9a2394834518828c2),(24,p 0x6cd5a86ad254a41c99a294824418820c2)] ?_
  decide +kernel

theorem step68523 : Forces 14 118 12 [1,4,0,8,0,0,6,0,3,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step68524 : Forces 14 118 12 [1,4,11,8,0,0,6,0,3,0,10,7,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step68525 : Forces 14 118 12 [1,4,0,8,11,0,6,0,3,0,10,7,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step68526 : Forces 14 118 12 [1,4,0,8,0,11,6,0,3,0,10,7,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step68527 : Forces 14 118 12 [1,4,0,8,0,0,6,11,3,0,10,7,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step68528 : Forces 14 118 12 [1,4,0,8,0,0,6,0,3,11,10,7,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step36148 : Forces 14 118 11 [1,4,0,8,0,0,6,0,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step68523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68524⟩, True.intro⟩, step68525⟩, step68526⟩, True.intro⟩, step68527⟩, True.intro⟩, step68528⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19151 : Forces 14 118 10 [1,4,0,8,0,0,6,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step36142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36143⟩, True.intro⟩, step36144⟩, step36145⟩, True.intro⟩, step36146⟩, True.intro⟩, step36147⟩, step36148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10028 : Forces 14 118 9 [1,4,0,8,0,0,6,0,3,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step19151
  decide +kernel

theorem step36149 : Forces 14 118 11 [1,4,0,0,8,0,6,0,3,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step68529 : Forces 14 118 12 [1,4,10,0,8,0,6,0,3,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step68530 : Forces 14 118 12 [1,4,10,11,8,0,6,0,3,0,0,7,2] [] Required := by
  refine priced 9999 [(377,p 0x1b6cd524b94839324c50e620630c3184),(189,p 0x6db35492e520e4c83143988),(189,p 0x6db35492a4a0e4c73143188),(188,p 0x6db31492a4a0e4c73143188),(189,p 0x36a94a49325071e318a),(189,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step114876 : Forces 14 118 13 [1,4,10,0,8,11,6,0,3,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step114877 : Forces 14 118 13 [1,4,10,12,8,11,6,0,3,0,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step114878 : Forces 14 118 13 [1,4,10,0,8,11,6,12,3,0,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step114879 : Forces 14 118 13 [1,4,10,0,8,11,6,0,3,12,0,7,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step114880 : Forces 14 118 13 [1,4,10,0,8,11,6,0,3,0,12,7,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step68531 : Forces 14 118 12 [1,4,10,0,8,11,6,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step114876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114877⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114878⟩, True.intro⟩, step114879⟩, step114880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68532 : Forces 14 118 12 [1,4,10,0,8,0,6,11,3,0,0,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step68533 : Forces 14 118 12 [1,4,10,0,8,0,6,0,3,11,0,7,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step114881 : Forces 14 118 13 [1,4,10,0,8,0,6,0,3,0,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step114882 : Forces 14 118 13 [1,4,10,12,8,0,6,0,3,0,11,7,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step114883 : Forces 14 118 13 [1,4,10,0,8,12,6,0,3,0,11,7,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step114884 : Forces 14 118 13 [1,4,10,0,8,0,6,12,3,0,11,7,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step114885 : Forces 14 118 13 [1,4,10,0,8,0,6,0,3,12,11,7,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step68534 : Forces 14 118 12 [1,4,10,0,8,0,6,0,3,0,11,7,2] [] Required := by
  refine splitGap ?_ step114881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114882⟩, True.intro⟩, step114883⟩, True.intro⟩, step114884⟩, True.intro⟩, step114885⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36150 : Forces 14 118 11 [1,4,10,0,8,0,6,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step68529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68530⟩, True.intro⟩, step68531⟩, True.intro⟩, step68532⟩, True.intro⟩, step68533⟩, step68534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36151 : Forces 14 118 11 [1,4,0,10,8,0,6,0,3,0,0,7,2] [] Required := by
  refine priced 9999 [(932,p 0x6db35492a520e4c831439882c518828c2),(85,p 0x6d72949264a0e44731439882c418820c2),(169,p 0x36a94a493250722398a24318818c2),(85,p 0x3652944c941c398c24318818c2)] ?_
  decide +kernel

theorem step36152 : Forces 14 118 11 [1,4,0,0,8,10,6,0,3,0,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x6db35492a520e250612828f2c518828c2),(1,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step36153 : Forces 14 118 11 [1,4,0,0,8,0,6,10,3,0,0,7,2] [] Required := by
  refine priced 13 [(1,p 0x6db354916a40a51c992628f2c518828c2),(1,p 0x1b54a52478c628b1c318818c2)] ?_
  decide +kernel

theorem step36154 : Forces 14 118 11 [1,4,0,0,8,0,6,0,3,10,0,7,2] [] Required := by
  refine priced 20 [(1,p 0x6cd5a86ad25ca41c990628f34518828c2),(1,p 0x6cd5a86ad25ca41c990628d2c518828c2)] ?_
  decide +kernel

theorem step68535 : Forces 14 118 12 [1,4,0,0,8,0,6,0,3,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step114886 : Forces 14 118 13 [1,4,11,0,8,0,6,0,3,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step114887 : Forces 14 118 13 [1,4,11,12,8,0,6,0,3,0,10,7,2] [] Required := by
  refine priced 10001 [(909,p 0x1b35492a520e4c83143988),(455,p 0xa94a49325071e398a)] ?_
  decide +kernel

theorem step151157 : Forces 14 118 14 [1,4,11,0,8,12,6,0,3,0,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa497290712830841478c41852082902),(2,p 0x6ca524a92838841868841842082102),(2,p 0x52944c841c2108)] ?_
  decide +kernel

theorem step151158 : Forces 14 118 14 [1,4,11,13,8,12,6,0,3,0,10,7,2] [] Required := by
  refine priced 10000 [(714,p 0x366a924c941c4a0c),(1429,p 0x172949264a0e)] ?_
  decide +kernel

theorem step151159 : Forces 14 118 14 [1,4,11,0,8,12,6,13,3,0,10,7,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step151160 : Forces 14 118 14 [1,4,11,0,8,12,6,0,3,13,10,7,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step114888 : Forces 14 118 13 [1,4,11,0,8,12,6,0,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step151157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151158⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151159⟩, True.intro⟩, step151160⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114889 : Forces 14 118 13 [1,4,11,0,8,0,6,12,3,0,10,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step114890 : Forces 14 118 13 [1,4,11,0,8,0,6,0,3,12,10,7,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step68536 : Forces 14 118 12 [1,4,11,0,8,0,6,0,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step114886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114887⟩, True.intro⟩, step114888⟩, True.intro⟩, step114889⟩, True.intro⟩, step114890⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68537 : Forces 14 118 12 [1,4,0,11,8,0,6,0,3,0,10,7,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step68538 : Forces 14 118 12 [1,4,0,0,8,11,6,0,3,0,10,7,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step68539 : Forces 14 118 12 [1,4,0,0,8,0,6,11,3,0,10,7,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step68540 : Forces 14 118 12 [1,4,0,0,8,0,6,0,3,11,10,7,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step36155 : Forces 14 118 11 [1,4,0,0,8,0,6,0,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step68535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68536⟩, step68537⟩, True.intro⟩, step68538⟩, True.intro⟩, step68539⟩, True.intro⟩, step68540⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19152 : Forces 14 118 10 [1,4,0,0,8,0,6,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step36149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36150⟩, step36151⟩, True.intro⟩, step36152⟩, True.intro⟩, step36153⟩, True.intro⟩, step36154⟩, step36155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10029 : Forces 14 118 9 [1,4,0,0,8,0,6,0,3,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step19152
  decide +kernel

theorem step36156 : Forces 14 118 11 [1,4,0,0,0,8,6,0,3,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step36157 : Forces 14 118 11 [1,4,10,0,0,8,6,0,3,0,0,7,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step68541 : Forces 14 118 12 [1,4,0,10,0,8,6,0,3,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step68542 : Forces 14 118 12 [1,4,11,10,0,8,6,0,3,0,0,7,2] [] Required := by
  refine priced 25 [(2,p 0x36d9aa495290712830f1ca40a51852882942),(1,p 0x6d72949264a0e21061e2948),(1,p 0x36a94a49325071a2948)] ?_
  decide +kernel

theorem step68543 : Forces 14 118 12 [1,4,0,10,11,8,6,0,3,0,0,7,2] [] Required := by
  refine priced 10002 [(97,p 0x36d9aa49b2d071483094144a083c718838c2),(97,p 0x36d9aa49729071283094144a083c718838c2),(97,p 0x36d9aa49729071283094144a083c618830c2),(583,p 0x1b6cd524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step68544 : Forces 14 118 12 [1,4,0,10,0,8,6,11,3,0,0,7,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step68545 : Forces 14 118 12 [1,4,0,10,0,8,6,0,3,11,0,7,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step114891 : Forces 14 118 13 [1,4,0,10,0,8,6,0,3,0,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step114892 : Forces 14 118 13 [1,4,12,10,0,8,6,0,3,0,11,7,2] [] Required := by
  refine priced 10001 [(588,p 0xd9aa495250712830f1ca40a51852882942),(1177,p 0x172d49264a0e21061e2948)] ?_
  decide +kernel

theorem step114893 : Forces 14 118 13 [1,4,0,10,12,8,6,0,3,0,11,7,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step114894 : Forces 14 118 13 [1,4,0,10,0,8,6,12,3,0,11,7,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step114895 : Forces 14 118 13 [1,4,0,10,0,8,6,0,3,12,11,7,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step68546 : Forces 14 118 12 [1,4,0,10,0,8,6,0,3,0,11,7,2] [] Required := by
  refine splitGap ?_ step114891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114892⟩, True.intro⟩, step114893⟩, True.intro⟩, True.intro⟩, step114894⟩, True.intro⟩, step114895⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36158 : Forces 14 118 11 [1,4,0,10,0,8,6,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step68541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68542⟩, True.intro⟩, step68543⟩, True.intro⟩, True.intro⟩, step68544⟩, True.intro⟩, step68545⟩, step68546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68547 : Forces 14 118 12 [1,4,0,0,10,8,6,0,3,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step68548 : Forces 14 118 12 [1,4,11,0,10,8,6,0,3,0,0,7,2] [] Required := by
  refine priced 9999 [(833,p 0x36d9aa495290712830941478c41852082902),(417,p 0xdaa52924c841c2108),(417,p 0x36a94a4884202108)] ?_
  decide +kernel

theorem step68549 : Forces 14 118 12 [1,4,0,11,10,8,6,0,3,0,0,7,2] [] Required := by
  refine priced 10002 [(97,p 0x36d9aa49b2d071483094144a083c718838c2),(97,p 0x36d9aa49729071283094144a083c718838c2),(97,p 0x36d9aa49729071283094144a083c618830c2),(583,p 0x1b6cd524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step68550 : Forces 14 118 12 [1,4,0,0,10,8,6,11,3,0,0,7,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step68551 : Forces 14 118 12 [1,4,0,0,10,8,6,0,3,11,0,7,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step68552 : Forces 14 118 12 [1,4,0,0,10,8,6,0,3,0,11,7,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step36159 : Forces 14 118 11 [1,4,0,0,10,8,6,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step68547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68548⟩, step68549⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68550⟩, True.intro⟩, step68551⟩, step68552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36160 : Forces 14 118 11 [1,4,0,0,0,8,6,10,3,0,0,7,2] [] Required := by
  refine priced 10003 [(260,p 0x6db35491aa40d51c5a8c5533c618830c2),(649,p 0x1b6ca52452903cd24418820c2),(260,p 0x1b54a52452903cd24418820c2),(389,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step36161 : Forces 14 118 11 [1,4,0,0,0,8,6,0,3,10,0,7,2] [] Required := by
  refine priced 100 [(6,p 0x6cd5a86ad25ca41c520c44f34518828c2),(2,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x6cd5a86ad254941c4a0c3cd24418820c2),(1,p 0xc5ac314a1c318818c2)] ?_
  decide +kernel

theorem step68553 : Forces 14 118 12 [1,4,0,0,0,8,6,0,3,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step114896 : Forces 14 118 13 [1,4,11,0,0,8,6,0,3,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e25062278c41852082902),(2,p 0x1b29492a4a0e21061e68841842082102),(2,p 0x14a51321071a2108)] ?_
  decide +kernel

theorem step114897 : Forces 14 118 13 [1,4,11,12,0,8,6,0,3,0,10,7,2] [] Required := by
  refine priced 10001 [(588,p 0xd9aa495250712830f1ca40a51852882942),(1177,p 0x172d49264a0e21061e2948)] ?_
  decide +kernel

theorem step151161 : Forces 14 118 14 [1,4,11,0,12,8,6,0,3,0,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa497290712830841478c41852082902),(2,p 0x6ca524a92838841868841842082102),(2,p 0x52944c841c2108)] ?_
  decide +kernel

theorem step151162 : Forces 14 118 14 [1,4,11,13,12,8,6,0,3,0,10,7,2] [] Required := by
  refine priced 10000 [(714,p 0x366a924c941c4a0c),(1429,p 0x172949264a0e)] ?_
  decide +kernel

theorem step151163 : Forces 14 118 14 [1,4,11,0,12,8,6,13,3,0,10,7,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step151164 : Forces 14 118 14 [1,4,11,0,12,8,6,0,3,13,10,7,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step114898 : Forces 14 118 13 [1,4,11,0,12,8,6,0,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step151161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151162⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151163⟩, True.intro⟩, step151164⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114899 : Forces 14 118 13 [1,4,11,0,0,8,6,12,3,0,10,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step114900 : Forces 14 118 13 [1,4,11,0,0,8,6,0,3,12,10,7,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step68554 : Forces 14 118 12 [1,4,11,0,0,8,6,0,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step114896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114897⟩, step114898⟩, True.intro⟩, True.intro⟩, step114899⟩, True.intro⟩, step114900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114901 : Forces 14 118 13 [1,4,0,11,0,8,6,0,3,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step114902 : Forces 14 118 13 [1,4,12,11,0,8,6,0,3,0,10,7,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step114903 : Forces 14 118 13 [1,4,0,11,12,8,6,0,3,0,10,7,2] [] Required := by
  refine priced 10 [(1,p 0x6cd524a9483894184a0a34518828c2)] ?_
  decide +kernel

theorem step114904 : Forces 14 118 13 [1,4,0,11,0,8,6,12,3,0,10,7,2] [] Required := by
  refine priced 10003 [(278,p 0xd9aa48d5205a8e294626494834618830c2),(278,p 0x325a9229481e314824418820c2),(833,p 0x2e5a9229481e314824418820c2)] ?_
  decide +kernel

theorem step114905 : Forces 14 118 13 [1,4,0,11,0,8,6,0,3,12,10,7,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step68555 : Forces 14 118 12 [1,4,0,11,0,8,6,0,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step114901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114902⟩, True.intro⟩, step114903⟩, True.intro⟩, True.intro⟩, step114904⟩, True.intro⟩, step114905⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68556 : Forces 14 118 12 [1,4,0,0,11,8,6,0,3,0,10,7,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step68557 : Forces 14 118 12 [1,4,0,0,0,8,6,11,3,0,10,7,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step68558 : Forces 14 118 12 [1,4,0,0,0,8,6,0,3,11,10,7,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step36162 : Forces 14 118 11 [1,4,0,0,0,8,6,0,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step68553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68554⟩, step68555⟩, step68556⟩, True.intro⟩, True.intro⟩, step68557⟩, True.intro⟩, step68558⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19153 : Forces 14 118 10 [1,4,0,0,0,8,6,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step36156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36157⟩, step36158⟩, step36159⟩, True.intro⟩, True.intro⟩, step36160⟩, True.intro⟩, step36161⟩, step36162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10030 : Forces 14 118 9 [1,4,0,0,0,8,6,0,3,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step19153
  decide +kernel

theorem step10031 : Forces 14 118 9 [1,4,0,0,0,0,6,8,3,0,0,7,2] [] Required := by
  refine priced 10002 [(328,p 0xdb66a92354816a3954d334518828c2),(164,p 0xdb66a92314816a3934cf2c518828c2),(328,p 0x6d7294914a4133cb24418820c2),(54,p 0x36a94a49334b24318818c2),(765,p 0x36a94a48f2cb24318818c2)] ?_
  decide +kernel

theorem step10032 : Forces 14 118 9 [1,4,0,0,0,0,6,0,3,8,0,7,2] [] Required := by
  refine priced 10001 [(169,p 0xd9ab50d5a4b9483954cf34518828c2),(424,p 0xd9ab50d5a4b94839344f34518828c2),(170,p 0xd9ab50d5a4b94839344f2c518828c2),(254,p 0xd9ab50d5a4a9483933cd2c418820c2),(85,p 0x2d6b1e294a1c318818c2)] ?_
  decide +kernel

theorem step36163 : Forces 14 118 11 [1,4,0,0,0,0,6,0,3,0,8,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step36164 : Forces 14 118 11 [1,4,10,0,0,0,6,0,3,0,8,7,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step68559 : Forces 14 118 12 [1,4,0,10,0,0,6,0,3,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step68560 : Forces 14 118 12 [1,4,11,10,0,0,6,0,3,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step114906 : Forces 14 118 13 [1,4,0,10,11,0,6,0,3,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step114907 : Forces 14 118 13 [1,4,12,10,11,0,6,0,3,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step151165 : Forces 14 118 14 [1,4,0,10,11,12,6,0,3,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step151166 : Forces 14 118 14 [1,4,13,10,11,12,6,0,3,0,8,7,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step151167 : Forces 14 118 14 [1,4,0,10,11,12,6,13,3,0,8,7,2] [] Required := by
  refine priced 9999 [(833,p 0xd9aa48b520528e2c518828c2),(834,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step151168 : Forces 14 118 14 [1,4,0,10,11,12,6,0,3,13,8,7,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step114908 : Forces 14 118 13 [1,4,0,10,11,12,6,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step151165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151166⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151167⟩, True.intro⟩, step151168⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114909 : Forces 14 118 13 [1,4,0,10,11,0,6,12,3,0,8,7,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step114910 : Forces 14 118 13 [1,4,0,10,11,0,6,0,3,12,8,7,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step68561 : Forces 14 118 12 [1,4,0,10,11,0,6,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step114906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114907⟩, True.intro⟩, True.intro⟩, step114908⟩, True.intro⟩, step114909⟩, True.intro⟩, step114910⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68562 : Forces 14 118 12 [1,4,0,10,0,11,6,0,3,0,8,7,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step68563 : Forces 14 118 12 [1,4,0,10,0,0,6,11,3,0,8,7,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step68564 : Forces 14 118 12 [1,4,0,10,0,0,6,0,3,11,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step36165 : Forces 14 118 11 [1,4,0,10,0,0,6,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step68559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68560⟩, True.intro⟩, step68561⟩, step68562⟩, True.intro⟩, step68563⟩, True.intro⟩, step68564⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68565 : Forces 14 118 12 [1,4,0,0,10,0,6,0,3,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step68566 : Forces 14 118 12 [1,4,11,0,10,0,6,0,3,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step114911 : Forces 14 118 13 [1,4,0,11,10,0,6,0,3,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step114912 : Forces 14 118 13 [1,4,12,11,10,0,6,0,3,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step151169 : Forces 14 118 14 [1,4,0,11,10,12,6,0,3,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step151170 : Forces 14 118 14 [1,4,13,11,10,12,6,0,3,0,8,7,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step151171 : Forces 14 118 14 [1,4,0,11,10,12,6,13,3,0,8,7,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step151172 : Forces 14 118 14 [1,4,0,11,10,12,6,0,3,13,8,7,2] [] Required := by
  refine collision 4 7 9 12 28 ?_
  decide +kernel

theorem step114913 : Forces 14 118 13 [1,4,0,11,10,12,6,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step151169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151170⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151171⟩, True.intro⟩, step151172⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114914 : Forces 14 118 13 [1,4,0,11,10,0,6,12,3,0,8,7,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step114915 : Forces 14 118 13 [1,4,0,11,10,0,6,0,3,12,8,7,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step68567 : Forces 14 118 12 [1,4,0,11,10,0,6,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step114911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114912⟩, True.intro⟩, True.intro⟩, step114913⟩, True.intro⟩, step114914⟩, True.intro⟩, step114915⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68568 : Forces 14 118 12 [1,4,0,0,10,11,6,0,3,0,8,7,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step68569 : Forces 14 118 12 [1,4,0,0,10,0,6,11,3,0,8,7,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step68570 : Forces 14 118 12 [1,4,0,0,10,0,6,0,3,11,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step36166 : Forces 14 118 11 [1,4,0,0,10,0,6,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step68565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68566⟩, step68567⟩, True.intro⟩, step68568⟩, True.intro⟩, step68569⟩, True.intro⟩, step68570⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68571 : Forces 14 118 12 [1,4,0,0,0,10,6,0,3,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step68572 : Forces 14 118 12 [1,4,11,0,0,10,6,0,3,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step114916 : Forces 14 118 13 [1,4,0,11,0,10,6,0,3,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step114917 : Forces 14 118 13 [1,4,12,11,0,10,6,0,3,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step151173 : Forces 14 118 14 [1,4,0,11,12,10,6,0,3,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step151174 : Forces 14 118 14 [1,4,13,11,12,10,6,0,3,0,8,7,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step151175 : Forces 14 118 14 [1,4,0,11,12,10,6,13,3,0,8,7,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step151176 : Forces 14 118 14 [1,4,0,11,12,10,6,0,3,13,8,7,2] [] Required := by
  refine collision 4 7 9 12 28 ?_
  decide +kernel

theorem step114918 : Forces 14 118 13 [1,4,0,11,12,10,6,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step151173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151175⟩, True.intro⟩, step151176⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114919 : Forces 14 118 13 [1,4,0,11,0,10,6,12,3,0,8,7,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step114920 : Forces 14 118 13 [1,4,0,11,0,10,6,0,3,12,8,7,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step68573 : Forces 14 118 12 [1,4,0,11,0,10,6,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step114916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114917⟩, True.intro⟩, step114918⟩, True.intro⟩, True.intro⟩, step114919⟩, True.intro⟩, step114920⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114921 : Forces 14 118 13 [1,4,0,0,11,10,6,0,3,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step114922 : Forces 14 118 13 [1,4,12,0,11,10,6,0,3,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step151177 : Forces 14 118 14 [1,4,0,12,11,10,6,0,3,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step151178 : Forces 14 118 14 [1,4,13,12,11,10,6,0,3,0,8,7,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step151179 : Forces 14 118 14 [1,4,0,12,11,10,6,13,3,0,8,7,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step151180 : Forces 14 118 14 [1,4,0,12,11,10,6,0,3,13,8,7,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step114923 : Forces 14 118 13 [1,4,0,12,11,10,6,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step151177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151178⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151179⟩, True.intro⟩, step151180⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114924 : Forces 14 118 13 [1,4,0,0,11,10,6,12,3,0,8,7,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step114925 : Forces 14 118 13 [1,4,0,0,11,10,6,0,3,12,8,7,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step68574 : Forces 14 118 12 [1,4,0,0,11,10,6,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step114921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114922⟩, step114923⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114924⟩, True.intro⟩, step114925⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68575 : Forces 14 118 12 [1,4,0,0,0,10,6,11,3,0,8,7,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step68576 : Forces 14 118 12 [1,4,0,0,0,10,6,0,3,11,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step36167 : Forces 14 118 11 [1,4,0,0,0,10,6,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step68571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68572⟩, step68573⟩, step68574⟩, True.intro⟩, True.intro⟩, step68575⟩, True.intro⟩, step68576⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36168 : Forces 14 118 11 [1,4,0,0,0,0,6,10,3,0,8,7,2] [] Required := by
  refine priced 9999 [(476,p 0x366a92354816a3954cf2c518828c2),(953,p 0xa94a48f34b1c318818c2),(952,p 0x14a50f2cb1c318818c2)] ?_
  decide +kernel

theorem step36169 : Forces 14 118 11 [1,4,0,0,0,0,6,0,3,10,8,7,2] [] Required := by
  refine priced 58 [(4,p 0xb94839344f34518828c2),(2,p 0xa9283913cd24418820c2),(2,p 0x990838f3491c318818c2)] ?_
  decide +kernel

theorem step19154 : Forces 14 118 10 [1,4,0,0,0,0,6,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step36163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36164⟩, step36165⟩, step36166⟩, step36167⟩, True.intro⟩, step36168⟩, True.intro⟩, step36169⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10033 : Forces 14 118 9 [1,4,0,0,0,0,6,0,3,0,8,7,2] [] Required := by
  refine advance 11 13 ?_ step19154
  decide +kernel

theorem step4273 : Forces 14 118 8 [1,4,0,0,0,0,6,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step10026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10027⟩, step10028⟩, step10029⟩, step10030⟩, True.intro⟩, step10031⟩, True.intro⟩, step10032⟩, step10033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1929 : Forces 14 118 7 [1,4,0,0,0,0,0,6,3,0,0,0,2] [] Required := by
  refine priced 10000 [(313,p 0x6db6cd5246a905d54cf34618830c2),(312,p 0x6db6cd5246a905534cf34518828c2),(156,p 0x6db5ca52452904d334b24418820c2),(156,p 0x6db5ca52452904cf34b24418820c2),(157,p 0x365ad63cd2c91c318818c2),(781,p 0x6cb5ac79a59218c6)] ?_
  decide +kernel

theorem step1930 : Forces 14 118 7 [1,4,0,0,0,0,0,0,3,6,0,0,2] [] Required := by
  refine priced 10002 [(27,p 0x6db356a1ab49b5d554f34618830c2),(438,p 0x6db356a1ab49755544f34518828c2),(411,p 0x6db356a1ab4975533cd34518828c2),(109,p 0x6db356a1ab4955533cb24418820c2),(178,p 0xd96b5913cd2c91c318818c2),(465,p 0xd63079a294a)] ?_
  decide +kernel

theorem step4274 : Forces 14 118 8 [1,4,0,0,0,0,0,0,3,0,6,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6cd62cd9aa49755344f34518828c2),(2,p 0x6cd62cd94a4954d13cd24418820c2),(2,p 0x1b358b14a51344f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step4275 : Forces 14 118 8 [1,4,7,0,0,0,0,0,3,0,6,0,2] [] Required := by
  refine priced 10000 [(652,p 0x366b166cd524baa9a278c41852082902),(435,p 0x366b165cb5249a679a58841842082102),(217,p 0x366b1654a5249a279a2108),(218,p 0x366b1654a52499e79a2108),(217,p 0xd9ac58a52899e79a2108),(218,p 0x358c2279a294a)] ?_
  decide +kernel

end Pure14L118
