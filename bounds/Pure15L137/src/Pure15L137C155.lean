import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5578 : Forces 15 137 11 [1,3,0,0,0,8,0,6,0,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5192d282a49cc44f34518828c2),(2,p 0x3ae96b51729282641cc3cd24418820c2),(2,p 0xe96b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step12717 : Forces 15 137 12 [1,3,10,0,0,8,0,6,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e62278c41852082902),(2,p 0x1d74b5a8b94941320e61e68841842082102),(2,p 0x74b5aca9294111ce61a2108)] ?_
  decide +kernel

theorem step12718 : Forces 15 137 12 [1,3,10,11,0,8,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 10000 [(476,p 0xeba72d45cb4a0a92731118a40c51862883142),(1429,p 0x1d64b5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step22980 : Forces 15 137 13 [1,3,10,0,11,8,0,6,0,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0a92730839478c41852082902),(2,p 0xeba5ad45ca4a0990730739468841842082102),(2,p 0x1d2d6b2a4a504473982108)] ?_
  decide +kernel

theorem step22981 : Forces 15 137 13 [1,3,10,12,11,8,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0a92730839439c8),(2,p 0x75d2d6a2e52504c839839ca),(2,p 0xe96b59525282239cc)] ?_
  decide +kernel

theorem step22982 : Forces 15 137 13 [1,3,10,0,11,8,12,6,0,9,0,0,5,2] [] Required := by
  refine priced 9999 [(714,p 0x75d396a325a50292714930949478c41862083102),(715,p 0xeae5ad44c94a02108),(714,p 0x325ad6)] ?_
  decide +kernel

theorem step22983 : Forces 15 137 13 [1,3,10,0,11,8,0,6,12,9,0,0,5,2] [] Required := by
  refine priced 10000 [(154,p 0x75d396a1cb48c5a0b94730939478c41862083102),(615,p 0x75d396a18b48b5a0a94730939468c41862083102),(308,p 0xeae5ad44473982108),(308,p 0xe96b58739c2108)] ?_
  decide +kernel

theorem step22984 : Forces 15 137 13 [1,3,10,0,11,8,0,6,0,9,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e62c73145cb4a0a92730839468a41852082902)] ?_
  decide +kernel

theorem step22985 : Forces 15 137 13 [1,3,10,0,11,8,0,6,0,9,0,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step12719 : Forces 15 137 12 [1,3,10,0,11,8,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step22980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22981⟩, True.intro⟩, True.intro⟩, step22982⟩, True.intro⟩, step22983⟩, True.intro⟩, step22984⟩, step22985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12720 : Forces 15 137 12 [1,3,10,0,0,8,11,6,0,9,0,0,5,2] [] Required := by
  refine priced 9999 [(417,p 0xeba72d45cb4a0524e25262278c41852082902),(416,p 0xeba72d45cb4a0524e25262268a41852082902),(834,p 0xeae5ad45494a06922106)] ?_
  decide +kernel

theorem step22986 : Forces 15 137 13 [1,3,10,0,0,8,0,6,11,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e62278c41852082902),(2,p 0x75d2d6a16b49320e61e68841842082102),(2,p 0xe96b5911ce61a2108)] ?_
  decide +kernel

theorem step22987 : Forces 15 137 13 [1,3,10,12,0,8,0,6,11,9,0,0,5,2] [] Required := by
  refine collision 0 4 7 10 26 ?_
  decide +kernel

theorem step22988 : Forces 15 137 13 [1,3,10,0,12,8,0,6,11,9,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step22989 : Forces 15 137 13 [1,3,10,0,0,8,12,6,11,9,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step22990 : Forces 15 137 13 [1,3,10,0,0,8,0,6,11,9,12,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x3a7316398a18c49528e62268c41852082902)] ?_
  decide +kernel

theorem step22991 : Forces 15 137 13 [1,3,10,0,0,8,0,6,11,9,0,12,5,2] [] Required := by
  refine collision 7 9 11 13 17 ?_
  decide +kernel

theorem step12721 : Forces 15 137 12 [1,3,10,0,0,8,0,6,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step22986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22987⟩, step22988⟩, True.intro⟩, step22989⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22990⟩, step22991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12722 : Forces 15 137 12 [1,3,10,0,0,8,0,6,0,9,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc58e628b96941524e62268a41852082902)] ?_
  decide +kernel

theorem step12723 : Forces 15 137 12 [1,3,10,0,0,8,0,6,0,9,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac4a521ce7162108)] ?_
  decide +kernel

theorem step5579 : Forces 15 137 11 [1,3,10,0,0,8,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step12717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12718⟩, step12719⟩, True.intro⟩, step12720⟩, True.intro⟩, step12721⟩, True.intro⟩, step12722⟩, step12723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12724 : Forces 15 137 12 [1,3,0,10,0,8,0,6,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e622394834518828c2),(2,p 0x1d74b5a8b94941320e61e314824418820c2),(2,p 0x1d2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step12725 : Forces 15 137 12 [1,3,11,10,0,8,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 10000 [(476,p 0xeba72d45cb4a0a92731118a40c51862883142),(1429,p 0x1d64b5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step12726 : Forces 15 137 12 [1,3,0,10,11,8,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 9999 [(233,p 0xeba72d464b4a0a94730939441c834618830c2),(465,p 0xeba72d464b4a0a92730839439c834518828c2),(232,p 0xeba72d45cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step12727 : Forces 15 137 12 [1,3,0,10,0,8,11,6,0,9,0,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0xeba72d45cb4a0524e29262239482c518828c2),(666,p 0x75d2d6a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step22992 : Forces 15 137 13 [1,3,0,10,0,8,0,6,11,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step22993 : Forces 15 137 13 [1,3,12,10,0,8,0,6,11,9,0,0,5,2] [] Required := by
  refine collision 0 4 7 10 26 ?_
  decide +kernel

theorem step22994 : Forces 15 137 13 [1,3,0,10,12,8,0,6,11,9,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step22995 : Forces 15 137 13 [1,3,0,10,0,8,12,6,11,9,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step22996 : Forces 15 137 13 [1,3,0,10,0,8,0,6,11,9,12,0,5,2] [] Required := by
  refine priced 9999 [(278,p 0x74e62c731439891cc4172ce626414834618830c2),(416,p 0x1d398b1cc51524e622314834518828c2),(417,p 0xe9ac59320e61a314824418820c2)] ?_
  decide +kernel

theorem step22997 : Forces 15 137 13 [1,3,0,10,0,8,0,6,11,9,0,12,5,2] [] Required := by
  refine collision 7 9 11 13 17 ?_
  decide +kernel

theorem step12728 : Forces 15 137 12 [1,3,0,10,0,8,0,6,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step22992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22993⟩, True.intro⟩, step22994⟩, True.intro⟩, step22995⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22996⟩, step22997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12729 : Forces 15 137 12 [1,3,0,10,0,8,0,6,0,9,11,0,5,2] [] Required := by
  refine priced 25 [(1,p 0xe9cc58e628c96941524e622394834518828c2),(1,p 0xe9cc58e628b96941524e62239482c518828c2),(1,p 0x74e62cb94941320e61a314824418820c2)] ?_
  decide +kernel

theorem step22998 : Forces 15 137 13 [1,3,0,10,0,8,0,6,0,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step22999 : Forces 15 137 13 [1,3,12,10,0,8,0,6,0,9,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step23000 : Forces 15 137 13 [1,3,0,10,12,8,0,6,0,9,0,11,5,2] [] Required := by
  refine priced 82 [(2,p 0x3a72d474c4a0a94730939441c834618830c2),(3,p 0x3a72d464b4a0a94730839441c834618830c2),(1,p 0x3a72d464b4a0a92730839439c834618830c2),(1,p 0x3a72d45cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step23001 : Forces 15 137 13 [1,3,0,10,0,8,12,6,0,9,0,11,5,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step23002 : Forces 15 137 13 [1,3,0,10,0,8,0,6,12,9,0,11,5,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step23003 : Forces 15 137 13 [1,3,0,10,0,8,0,6,0,9,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step12730 : Forces 15 137 12 [1,3,0,10,0,8,0,6,0,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step22998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22999⟩, True.intro⟩, step23000⟩, True.intro⟩, step23001⟩, True.intro⟩, step23002⟩, True.intro⟩, step23003⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5580 : Forces 15 137 11 [1,3,0,10,0,8,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step12724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12725⟩, True.intro⟩, step12726⟩, True.intro⟩, step12727⟩, True.intro⟩, step12728⟩, True.intro⟩, step12729⟩, step12730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12731 : Forces 15 137 12 [1,3,0,0,10,8,0,6,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e610728f34518828c2),(2,p 0x1d74b5a8b94941320e60e728d24418820c2),(2,p 0x3a5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step23004 : Forces 15 137 13 [1,3,11,0,10,8,0,6,0,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0a92730839478c41852082902),(2,p 0xeba5ad45ca4a0990730739468841842082102),(2,p 0x1d2d6b2a4a504473982108)] ?_
  decide +kernel

theorem step23005 : Forces 15 137 13 [1,3,11,12,10,8,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0a92730839439c8),(2,p 0x75d2d6a2e52504c839839ca),(2,p 0xe96b59525282239cc)] ?_
  decide +kernel

theorem step23006 : Forces 15 137 13 [1,3,11,0,10,8,12,6,0,9,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step23007 : Forces 15 137 13 [1,3,11,0,10,8,0,6,12,9,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step23008 : Forces 15 137 13 [1,3,11,0,10,8,0,6,0,9,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e62c73145cb4a0a92730839468a41852082902)] ?_
  decide +kernel

theorem step23009 : Forces 15 137 13 [1,3,11,0,10,8,0,6,0,9,0,12,5,2] [] Required := by
  refine priced 9999 [(714,p 0x3a72d45ca4a0990730839468a41852082902),(1429,p 0xb5ac992940839c2108),(714,p 0xb5ac992940739c2108),(1429,p 0x2d6b12948739c2108)] ?_
  decide +kernel

theorem step12732 : Forces 15 137 12 [1,3,11,0,10,8,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step23004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23005⟩, True.intro⟩, True.intro⟩, step23006⟩, True.intro⟩, step23007⟩, True.intro⟩, step23008⟩, step23009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12733 : Forces 15 137 12 [1,3,0,11,10,8,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 9999 [(233,p 0xeba72d464b4a0a94730939441c834618830c2),(465,p 0xeba72d464b4a0a92730839439c834518828c2),(232,p 0xeba72d45cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step12734 : Forces 15 137 12 [1,3,0,0,10,8,11,6,0,9,0,0,5,2] [] Required := by
  refine priced 10003 [(175,p 0xeba72d464b4a05a4e292612929134618830c2),(176,p 0xeba72d464b4a0524e292612929134618830c2),(351,p 0x75d396a2e5a50292712930f2c518828c2),(702,p 0x1d64b5a8a92940b1c318818c2),(175,p 0x1d5cb5a899294091c318818c2)] ?_
  decide +kernel

theorem step12735 : Forces 15 137 12 [1,3,0,0,10,8,0,6,11,9,0,0,5,2] [] Required := by
  refine priced 9999 [(344,p 0xeba72d439691ab41728e614729134618830c2),(137,p 0xeba72d4396918b41528e612729134618830c2),(69,p 0xeba72d42d6916b41528e612729134618830c2),(137,p 0xeba72d42d6916b41528e612728f34618830c2),(516,p 0x1d2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step12736 : Forces 15 137 12 [1,3,0,0,10,8,0,6,0,9,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc58e628b96941524e610728d2c518828c2)] ?_
  decide +kernel

theorem step12737 : Forces 15 137 12 [1,3,0,0,10,8,0,6,0,9,0,11,5,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step5581 : Forces 15 137 11 [1,3,0,0,10,8,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step12731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12732⟩, step12733⟩, True.intro⟩, True.intro⟩, step12734⟩, True.intro⟩, step12735⟩, True.intro⟩, step12736⟩, step12737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12738 : Forces 15 137 12 [1,3,0,0,0,8,10,6,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96940a49c4a4c44f34518828c2),(2,p 0xeba5ad45ca4a04a4e3cd24418820c2),(2,p 0x1d2d6b2a4a503491c318818c2)] ?_
  decide +kernel

theorem step12739 : Forces 15 137 12 [1,3,11,0,0,8,10,6,0,9,0,0,5,2] [] Required := by
  refine priced 9999 [(417,p 0xeba72d45cb4a0524e25262278c41852082902),(416,p 0xeba72d45cb4a0524e25262268a41852082902),(834,p 0xeae5ad45494a06922106)] ?_
  decide +kernel

theorem step12740 : Forces 15 137 12 [1,3,0,11,0,8,10,6,0,9,0,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0xeba72d45cb4a0524e29262239482c518828c2),(666,p 0x75d2d6a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step12741 : Forces 15 137 12 [1,3,0,0,11,8,10,6,0,9,0,0,5,2] [] Required := by
  refine priced 10003 [(175,p 0xeba72d464b4a05a4e292612929134618830c2),(176,p 0xeba72d464b4a0524e292612929134618830c2),(351,p 0x75d396a2e5a50292712930f2c518828c2),(702,p 0x1d64b5a8a92940b1c318818c2),(175,p 0x1d5cb5a899294091c318818c2)] ?_
  decide +kernel

theorem step12742 : Forces 15 137 12 [1,3,0,0,0,8,10,6,11,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad044f34518828c2),(2,p 0x1d74b5a85ad23cd24418820c2),(2,p 0x3a5ad63491c318818c2)] ?_
  decide +kernel

theorem step12743 : Forces 15 137 12 [1,3,0,0,0,8,10,6,0,9,11,0,5,2] [] Required := by
  refine priced 10001 [(556,p 0xe9cc58e628b96940a49c4a4c44f34518828c2),(555,p 0xe9cc58e628b96940a49c4a4c44d2c418820c2)] ?_
  decide +kernel

theorem step12744 : Forces 15 137 12 [1,3,0,0,0,8,10,6,0,9,0,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step5582 : Forces 15 137 11 [1,3,0,0,0,8,10,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step12738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12739⟩, step12740⟩, step12741⟩, True.intro⟩, True.intro⟩, True.intro⟩, step12742⟩, True.intro⟩, step12743⟩, step12744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12745 : Forces 15 137 12 [1,3,0,0,0,8,0,6,10,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d682a49cc44f34518828c2),(2,p 0xeba5ad42d692641cc3cd24418820c2),(2,p 0x1d2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step12746 : Forces 15 137 12 [1,3,11,0,0,8,0,6,10,9,0,0,5,2] [] Required := by
  refine priced 9997 [(274,p 0xeba72d4396918b41728e62678c41862083102),(342,p 0xeba72d4316916b41528e62268c41862083102),(69,p 0x7592d6a16b49320e61a58841842082102),(68,p 0x3ac96b5111ce61a58841842082102),(822,p 0xeae5ad44473986922106)] ?_
  decide +kernel

theorem step23010 : Forces 15 137 13 [1,3,0,11,0,8,0,6,10,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step23011 : Forces 15 137 13 [1,3,12,11,0,8,0,6,10,9,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step23012 : Forces 15 137 13 [1,3,0,11,12,8,0,6,10,9,0,0,5,2] [] Required := by
  refine priced 10004 [(667,p 0x75d396a1cb48c5a0a94730939441c834618830c2),(222,p 0x7572d6a2239cc24418820c2),(222,p 0x1d2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step23013 : Forces 15 137 13 [1,3,0,11,0,8,12,6,10,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d6822394834518828c2),(2,p 0xeba5ad42d691e314824418820c2),(2,p 0x74b5ac314a1c318818c2)] ?_
  decide +kernel

theorem step23014 : Forces 15 137 13 [1,3,0,11,0,8,0,6,10,9,12,0,5,2] [] Required := by
  refine priced 9999 [(278,p 0x74e62c731439891cc4172ce626414834618830c2),(416,p 0x1d398b1cc51524e622314834518828c2),(417,p 0xe9ac59320e61a314824418820c2)] ?_
  decide +kernel

theorem step23015 : Forces 15 137 13 [1,3,0,11,0,8,0,6,10,9,0,12,5,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step12747 : Forces 15 137 12 [1,3,0,11,0,8,0,6,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step23010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23011⟩, True.intro⟩, step23012⟩, True.intro⟩, step23013⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23014⟩, step23015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12748 : Forces 15 137 12 [1,3,0,0,11,8,0,6,10,9,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step12749 : Forces 15 137 12 [1,3,0,0,0,8,11,6,10,9,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step12750 : Forces 15 137 12 [1,3,0,0,0,8,0,6,10,9,11,0,5,2] [] Required := by
  refine priced 34 [(1,p 0xe9cc58e628731239882e59cc55134618830c2),(1,p 0xe9cc58e628731231882e51cc4cd34618830c2),(1,p 0x1d398b2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step12751 : Forces 15 137 12 [1,3,0,0,0,8,0,6,10,9,0,11,5,2] [] Required := by
  refine collision 7 9 11 13 16 ?_
  decide +kernel

theorem step5583 : Forces 15 137 11 [1,3,0,0,0,8,0,6,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step12745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12746⟩, step12747⟩, step12748⟩, True.intro⟩, step12749⟩, True.intro⟩, True.intro⟩, True.intro⟩, step12750⟩, step12751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5584 : Forces 15 137 11 [1,3,0,0,0,8,0,6,0,9,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1d398b1cc5172d282a49cc44d2c518828c2)] ?_
  decide +kernel

theorem step12752 : Forces 15 137 12 [1,3,0,0,0,8,0,6,0,9,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step12753 : Forces 15 137 12 [1,3,11,0,0,8,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step23016 : Forces 15 137 13 [1,3,0,11,0,8,0,6,0,9,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step23017 : Forces 15 137 13 [1,3,12,11,0,8,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step23018 : Forces 15 137 13 [1,3,0,11,12,8,0,6,0,9,0,10,5,2] [] Required := by
  refine priced 82 [(2,p 0x3a72d474c4a0a94730939441c834618830c2),(3,p 0x3a72d464b4a0a94730839441c834618830c2),(1,p 0x3a72d464b4a0a92730839439c834618830c2),(1,p 0x3a72d45cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step31602 : Forces 15 137 14 [1,3,0,11,0,8,12,6,0,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step31603 : Forces 15 137 14 [1,3,13,11,0,8,12,6,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step31604 : Forces 15 137 14 [1,3,0,11,13,8,12,6,0,9,0,10,5,2] [] Required := by
  refine priced 10000 [(455,p 0xe9cb5192d2814938a4984a4a34618830c2),(454,p 0x74e5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step36685 : Forces 15 137 15 [1,3,0,11,0,8,12,6,13,9,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step36686 : Forces 15 137 15 [1,3,14,11,0,8,12,6,13,9,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step36687 : Forces 15 137 15 [1,3,0,11,14,8,12,6,13,9,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step36688 : Forces 15 137 15 [1,3,0,11,0,8,12,6,13,9,14,10,5,2] [] Required := by
  refine collision 6 9 10 14 31 ?_
  decide +kernel

theorem step31605 : Forces 15 137 14 [1,3,0,11,0,8,12,6,13,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step36685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36686⟩, True.intro⟩, step36687⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36688⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31606 : Forces 15 137 14 [1,3,0,11,0,8,12,6,0,9,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x64b4a0524e252622394834518828c2),(2,p 0x2e525025271e314824418820c2),(2,p 0x5494a0314a1c318818c2)] ?_
  decide +kernel

theorem step23019 : Forces 15 137 13 [1,3,0,11,0,8,12,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step31602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31603⟩, True.intro⟩, step31604⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31605⟩, True.intro⟩, step31606⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31607 : Forces 15 137 14 [1,3,0,11,0,8,0,6,12,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step31608 : Forces 15 137 14 [1,3,13,11,0,8,0,6,12,9,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step31609 : Forces 15 137 14 [1,3,0,11,13,8,0,6,12,9,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step31610 : Forces 15 137 14 [1,3,0,11,0,8,13,6,12,9,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step31611 : Forces 15 137 14 [1,3,0,11,0,8,0,6,12,9,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step23020 : Forces 15 137 13 [1,3,0,11,0,8,0,6,12,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step31607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31608⟩, True.intro⟩, step31609⟩, True.intro⟩, step31610⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31611⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23021 : Forces 15 137 13 [1,3,0,11,0,8,0,6,0,9,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step12754 : Forces 15 137 12 [1,3,0,11,0,8,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step23016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23017⟩, True.intro⟩, step23018⟩, True.intro⟩, step23019⟩, True.intro⟩, step23020⟩, True.intro⟩, step23021⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23022 : Forces 15 137 13 [1,3,0,0,11,8,0,6,0,9,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step23023 : Forces 15 137 13 [1,3,12,0,11,8,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step23024 : Forces 15 137 13 [1,3,0,12,11,8,0,6,0,9,0,10,5,2] [] Required := by
  refine priced 82 [(2,p 0x3a72d474c4a0a94730939441c834618830c2),(3,p 0x3a72d464b4a0a94730839441c834618830c2),(1,p 0x3a72d464b4a0a92730839439c834618830c2),(1,p 0x3a72d45cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step31612 : Forces 15 137 14 [1,3,0,0,11,8,12,6,0,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step31613 : Forces 15 137 14 [1,3,13,0,11,8,12,6,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step31614 : Forces 15 137 14 [1,3,0,13,11,8,12,6,0,9,0,10,5,2] [] Required := by
  refine priced 10000 [(455,p 0xe9cb5192d2814938a4984a4a34618830c2),(454,p 0x74e5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step31615 : Forces 15 137 14 [1,3,0,0,11,8,12,6,13,9,0,10,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step31616 : Forces 15 137 14 [1,3,0,0,11,8,12,6,0,9,13,10,5,2] [] Required := by
  refine collision 4 8 9 13 37 ?_
  decide +kernel

theorem step23025 : Forces 15 137 13 [1,3,0,0,11,8,12,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step31612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31613⟩, step31614⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31615⟩, True.intro⟩, step31616⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23026 : Forces 15 137 13 [1,3,0,0,11,8,0,6,12,9,0,10,5,2] [] Required := by
  refine priced 10004 [(667,p 0x3a72d4396918b41528e612729134618830c2),(333,p 0xb5ac88e73091c318818c2),(333,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step23027 : Forces 15 137 13 [1,3,0,0,11,8,0,6,0,9,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step12755 : Forces 15 137 12 [1,3,0,0,11,8,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step23022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23023⟩, step23024⟩, True.intro⟩, True.intro⟩, step23025⟩, True.intro⟩, step23026⟩, True.intro⟩, step23027⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12756 : Forces 15 137 12 [1,3,0,0,0,8,11,6,0,9,0,10,5,2] [] Required := by
  refine collision 6 8 11 14 17 ?_
  decide +kernel

theorem step12757 : Forces 15 137 12 [1,3,0,0,0,8,0,6,11,9,0,10,5,2] [] Required := by
  refine collision 7 9 11 14 17 ?_
  decide +kernel

theorem step12758 : Forces 15 137 12 [1,3,0,0,0,8,0,6,0,9,11,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step5585 : Forces 15 137 11 [1,3,0,0,0,8,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step12752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12753⟩, step12754⟩, step12755⟩, True.intro⟩, step12756⟩, True.intro⟩, step12757⟩, True.intro⟩, step12758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2460 : Forces 15 137 10 [1,3,0,0,0,8,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step5578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5579⟩, step5580⟩, step5581⟩, True.intro⟩, step5582⟩, True.intro⟩, step5583⟩, True.intro⟩, step5584⟩, step5585⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
