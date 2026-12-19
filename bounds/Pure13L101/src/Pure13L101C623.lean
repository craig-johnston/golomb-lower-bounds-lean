import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2735 : Forces 13 101 6 [1,0,4,0,0,0,0,0,3,0,2,0] [5] Required := by
  refine priced 18 [(1,p 0x64c62cc98a4994d344f1483162882),(1,p 0x64c62cc98a4934d13cd1083122082),(1,p 0x64c62c62944d13cd14840e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step2736 : Forces 13 101 6 [1,5,4,0,0,0,0,0,3,0,2,0] [] Required := by
  refine priced 10002 [(204,p 0x32631664c524ca69a668c41852082102),(204,p 0x32631664c524ba69a668c41852082102),(204,p 0x32631664c524ba699e68a41852082102),(102,p 0x32631664c5249a699e58a41852082102),(102,p 0x32631664c5249a689e58a41852082102),(102,p 0x32631664c5249a689e58a41842082102),(306,p 0x32631664c5249a679e58a41842082102),(205,p 0x19318b3262924d33cf2c420c2104),(204,p 0x19318b2679e314a),(204,p 0xc630318c),(3469,p 0x6318)] ?_
  decide +kernel

theorem step2737 : Forces 13 101 6 [1,0,4,5,0,0,0,0,3,0,2,0] [] Required := by
  refine priced 10004 [(198,p 0x32631664c524cb2ba2414820a31a3082),(39,p 0x32631664c524cae99e39481ca3162882),(237,p 0x32631664c524baa89e314818a3162882),(40,p 0x32631664c524ba689e314818a3122082),(277,p 0x32631664c5249a689e314814a3122082),(39,p 0x32631664c5249a689a314814a3122082),(296,p 0x32631664a5249a289a294814a3122082),(317,p 0x19318b3252924d144d14a4122082)] ?_
  decide +kernel

theorem step2738 : Forces 13 101 6 [1,0,4,0,5,0,0,0,3,0,2,0] [] Required := by
  refine priced 10000 [(128,p 0x32631664c524cae992628f1c831a3082),(534,p 0x32631664c524ca6990628d1883162882),(706,p 0x32631664b5249a678e628b14830e1882),(42,p 0xc98c59729492689e398a10840e1882),(43,p 0x64c62cb94a4913cd18c50e1882),(321,p 0xc98c58f18c60e1882)] ?_
  decide +kernel

theorem step2739 : Forces 13 101 6 [1,0,4,0,0,5,0,0,3,0,2,0] [] Required := by
  refine priced 10001 [(250,p 0x32631664c524cae51cc4cf1c831a3082),(500,p 0x32631664c524ba649cc3cd1883122082),(250,p 0x32631664c5249a641cc3cd1083122082),(167,p 0x32631664b52499e39cc34910830e1882),(333,p 0xc98c58b52899e39cc34910830e1882),(250,p 0x64c62c89e39cc18a50e1882)] ?_
  decide +kernel

theorem step2740 : Forces 13 101 6 [1,0,4,0,0,0,5,0,3,0,2,0] [] Required := by
  refine priced 10003 [(87,p 0x32631664c524c9883974cf1c831a3082),(281,p 0x32631664c524c9683934cf1c83162882),(22,p 0x32631664c524a9283934cb1483122082),(865,p 0x32631664c52499283913cb1483122082),(87,p 0xc98c5972d49264a0e44f10840e1882),(303,p 0xc98c58d14a50e1882)] ?_
  decide +kernel

theorem step2741 : Forces 13 101 6 [1,0,4,0,0,0,0,5,3,0,2,0] [] Required := by
  refine priced 10002 [(411,p 0x32631664c524629055344d1883162882),(222,p 0x32631664c52462904d344d1883162882),(126,p 0x32631664c5245a904d144d1483162882),(159,p 0x32631664b52452904d144b1483162882),(601,p 0x64c62c629445134910830e1882),(32,p 0x64c62c629444d2c910830e1882),(31,p 0x64c62c529444d14a50e1882),(665,p 0x6318)] ?_
  decide +kernel

theorem step2742 : Forces 13 101 6 [1,0,4,0,0,0,0,0,3,5,2,0] [] Required := by
  refine priced 18 [(1,p 0x326316318a18c4994d344f1483162882),(1,p 0x326316318a18c4934d13cd1083122082),(1,p 0x64c62c63144d13cd14840e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step6669 : Forces 13 101 7 [1,0,4,0,0,0,0,0,3,0,2,5] [6] Required := by
  refine priced 18 [(1,p 0xc98a4994d344f1483162882),(1,p 0xc98a4934d13cd1083122082),(1,p 0x62944d13cd14840e1882)] ?_
  decide +kernel

theorem step6670 : Forces 13 101 7 [1,6,4,0,0,0,0,0,3,0,2,5] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step6671 : Forces 13 101 7 [1,0,4,6,0,0,0,0,3,0,2,5] [] Required := by
  refine priced 10000 [(493,p 0x64c524ca699e394818a3162882),(132,p 0x64c524aa699e394818a3162882),(33,p 0x64c524aa699e314818a3162882),(164,p 0x64c524aa699e314814a3122082),(296,p 0x64c524aa699a314814a3122082),(198,p 0x3262924d344d18a4122082),(197,p 0x113cd14a50e1882),(658,p 0x39ce)] ?_
  decide +kernel

theorem step6672 : Forces 13 101 7 [1,0,4,0,6,0,0,0,3,0,2,5] [] Required := by
  refine priced 10000 [(139,p 0x64c524caa992628f1883162882),(69,p 0x64c524caa992628d1883162882),(139,p 0x64c524ca6992628d1883162882),(417,p 0x64c524ba6990628d1883162882),(555,p 0x64c5249a678e628b14830e1882),(417,p 0xf18c60e1882)] ?_
  decide +kernel

theorem step6673 : Forces 13 101 7 [1,0,4,0,0,6,0,0,3,0,2,5] [] Required := by
  refine priced 8 [(1,p 0x64c524ba649cc3cd1883122082),(1,p 0x39ce14a50a1082)] ?_
  decide +kernel

theorem step6674 : Forces 13 101 7 [1,0,4,0,0,0,6,0,3,0,2,5] [] Required := by
  refine priced 10002 [(133,p 0x64c524c9683934cf1c83162882),(221,p 0x64c524c9683934cf1883162882),(354,p 0x64c52499283933cb1483122082),(619,p 0x64c52499283913cb1483122082),(45,p 0x64c524992838f3cb10830e1882),(575,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step6675 : Forces 13 101 7 [1,0,4,0,0,0,0,6,3,0,2,5] [] Required := by
  refine priced 10002 [(213,p 0x64c52462905d34cd1883162882),(638,p 0x64c52462904d33cd1883162882),(213,p 0x64c52462904d33cd1483122082),(425,p 0x4cf14a50e1882)] ?_
  decide +kernel

theorem step6676 : Forces 13 101 7 [1,0,4,0,0,0,0,0,3,6,2,5] [] Required := by
  refine priced 18 [(1,p 0x194d344f1483162882),(1,p 0x134d13cd1083122082),(1,p 0x4d13cd14840e1882)] ?_
  decide +kernel

theorem step2743 : Forces 13 101 6 [1,0,4,0,0,0,0,0,3,0,2,5] [] Required := by
  refine splitGap ?_ step6669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6670⟩, True.intro⟩, step6671⟩, step6672⟩, step6673⟩, step6674⟩, step6675⟩, True.intro⟩, step6676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step890 : Forces 13 101 5 [1,0,4,0,0,0,0,0,3,0,2,0] [] Required := by
  refine splitGap ?_ step2735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2736⟩, True.intro⟩, step2737⟩, step2738⟩, step2739⟩, step2740⟩, step2741⟩, True.intro⟩, step2742⟩, True.intro⟩, step2743⟩
  decide +kernel

theorem step891 : Forces 13 101 5 [1,0,0,4,0,0,0,0,3,0,2,0] [] Required := by
  refine priced 10003 [(233,p 0x64c62cc98a4995d33c72906962882),(232,p 0x64c62cc98a4974d33c72906962882),(233,p 0x64c62cc98a4974d33c72905962882),(465,p 0x64c62cc98a4974d33c72905922082),(232,p 0xc98c58f18c60a1082)] ?_
  decide +kernel

theorem step2744 : Forces 13 101 6 [1,0,0,0,4,0,0,0,3,0,2,0] [5] Required := by
  refine priced 18 [(1,p 0x64c62cc98a4994d320c51e5962882),(1,p 0x64c62cc98a4934d11cc51a4922082),(1,p 0x19318b18a51344f18c51638e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step2745 : Forces 13 101 6 [1,5,0,0,4,0,0,0,3,0,2,0] [] Required := by
  refine priced 10002 [(247,p 0x32631664c524cb2992628f34618830c2),(123,p 0x32631664c524ca6992628f34618830c2),(247,p 0x32631664c524ca6992628f34518828c2),(618,p 0x32631664c5249a678e628b2c318818c2),(4197,p 0x6318)] ?_
  decide +kernel

theorem step2746 : Forces 13 101 6 [1,0,5,0,4,0,0,0,3,0,2,0] [] Required := by
  refine priced 10000 [(128,p 0x32631664c524cae992628f1c831a3082),(534,p 0x32631664c524ca6990628d1883162882),(706,p 0x32631664b5249a678e628b14830e1882),(42,p 0xc98c59729492689e398a10840e1882),(43,p 0x64c62cb94a4913cd18c50e1882),(321,p 0xc98c58f18c60e1882)] ?_
  decide +kernel

theorem step2747 : Forces 13 101 6 [1,0,0,5,4,0,0,0,3,0,2,0] [] Required := by
  refine priced 10002 [(247,p 0x32631664c524cb2992628731069a3082),(123,p 0x32631664c524ca6992628731069a3082),(247,p 0x32631664c524ca699262873106962882),(618,p 0x19318b3262924d33c731458e1882),(4197,p 0x6318)] ?_
  decide +kernel

theorem step2748 : Forces 13 101 6 [1,0,0,0,4,5,0,0,3,0,2,0] [] Required := by
  refine priced 10003 [(690,p 0x32631664c524caa49cc24e51e69a3082),(115,p 0x32631664c5249a641cc1ce51a48e1882),(115,p 0x32631664c52499e39cc1ce51a38e1882),(114,p 0x32631664c52499e39cc1ce51638e1882),(115,p 0xc98c59729492678e730739438e1882),(230,p 0xc98c59729492678e730739438a1082)] ?_
  decide +kernel

theorem step2749 : Forces 13 101 6 [1,0,0,0,4,0,5,0,3,0,2,0] [] Required := by
  refine priced 100 [(5,p 0x32631664c524c96839324c51e7962882),(1,p 0x32631664c524b94839324c51e7962882),(2,p 0x32631664c524992838f1cc51e5962882),(4,p 0x32631664c524992838f1cc51638e1882),(4,p 0x64c62c38a1082),(6,p 0x19318b0a1082)] ?_
  decide +kernel

theorem step2750 : Forces 13 101 6 [1,0,0,0,4,0,0,5,3,0,2,0] [] Required := by
  refine priced 82 [(1,p 0x32631664c52462905d324c5226962882),(3,p 0x32631664c52462905d324c51e6962882),(1,p 0x32631664c52462904d320c51e5962882),(3,p 0x32631664c52462904d320c51a5962882),(2,p 0x64c62c529434631438e1882)] ?_
  decide +kernel

theorem step2751 : Forces 13 101 6 [1,0,0,0,4,0,0,0,3,5,2,0] [] Required := by
  refine priced 18 [(1,p 0x326316318a18c4994d320c51e5962882),(1,p 0x326316318a18c4934d11cc51a4922082),(1,p 0x19318b18c51344f18c51638e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step6677 : Forces 13 101 7 [1,0,0,0,4,0,0,0,3,0,2,5] [6] Required := by
  refine priced 18 [(1,p 0xc98a4994d320c51e5962882),(1,p 0xc98a4934d11cc51a4922082),(1,p 0x18a51344f18c51638e1882)] ?_
  decide +kernel

theorem step6678 : Forces 13 101 7 [1,6,0,0,4,0,0,0,3,0,2,5] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step6679 : Forces 13 101 7 [1,0,6,0,4,0,0,0,3,0,2,5] [] Required := by
  refine priced 10000 [(139,p 0x64c524caa992628f1883162882),(69,p 0x64c524caa992628d1883162882),(139,p 0x64c524ca6992628d1883162882),(417,p 0x64c524ba6990628d1883162882),(555,p 0x64c5249a678e628b14830e1882),(417,p 0xf18c60e1882)] ?_
  decide +kernel

theorem step6680 : Forces 13 101 7 [1,0,0,6,4,0,0,0,3,0,2,5] [] Required := by
  refine priced 20 [(2,p 0x64c524caa98e62873106962882),(1,p 0x3cd18c50a1082),(1,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step6681 : Forces 13 101 7 [1,0,0,0,4,6,0,0,3,0,2,5] [] Required := by
  refine priced 10001 [(667,p 0x64c524ca649cc24e51e6962882),(666,p 0x64c5249a639cc1ce51a48e1882),(667,p 0x38a1082),(333,p 0xa1082)] ?_
  decide +kernel

theorem step6682 : Forces 13 101 7 [1,0,0,0,4,0,6,0,3,0,2,5] [] Required := by
  refine priced 16 [(1,p 0x64c524b96839324c51e7962882),(1,p 0x64c524992838f1cc51658e1882),(2,p 0xa1082)] ?_
  decide +kernel

theorem step6683 : Forces 13 101 7 [1,0,0,0,4,0,0,6,3,0,2,5] [] Required := by
  refine priced 50 [(1,p 0x64c524629065724c51e6962882),(3,p 0x64c52462904d320c51e5962882),(1,p 0x64c52462904d320c51a5962882)] ?_
  decide +kernel

theorem step6684 : Forces 13 101 7 [1,0,0,0,4,0,0,0,3,6,2,5] [] Required := by
  refine priced 18 [(1,p 0x194d320c51e5962882),(1,p 0x134d11cc51a4922082),(1,p 0x1344f18c51638e1882)] ?_
  decide +kernel

theorem step2752 : Forces 13 101 6 [1,0,0,0,4,0,0,0,3,0,2,5] [] Required := by
  refine splitGap ?_ step6677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6678⟩, step6679⟩, step6680⟩, True.intro⟩, step6681⟩, step6682⟩, step6683⟩, True.intro⟩, step6684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step892 : Forces 13 101 5 [1,0,0,0,4,0,0,0,3,0,2,0] [] Required := by
  refine splitGap ?_ step2744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2745⟩, step2746⟩, step2747⟩, True.intro⟩, step2748⟩, step2749⟩, step2750⟩, True.intro⟩, step2751⟩, True.intro⟩, step2752⟩
  decide +kernel

theorem step2753 : Forces 13 101 6 [1,0,0,0,0,4,0,0,3,0,2,0] [5] Required := by
  refine priced 18 [(1,p 0x64c62cc98a4994c939889e5962882),(1,p 0x64c62cc98a4934c839879a4922082),(1,p 0x19318b18a51344739869638e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step2754 : Forces 13 101 6 [1,5,0,0,0,4,0,0,3,0,2,0] [] Required := by
  refine priced 10000 [(158,p 0x32631664c524cae59cc4cf34618830c2),(340,p 0x32631664c524ca649cc4cd34518828c2),(746,p 0x32631664c5249a641cc3cd24418820c2),(68,p 0x32631664c52499e39cc3c91c318818c2),(23,p 0x19318b2278e730629418c6),(4208,p 0x6318)] ?_
  decide +kernel

theorem step2755 : Forces 13 101 6 [1,0,5,0,0,4,0,0,3,0,2,0] [] Required := by
  refine priced 10001 [(250,p 0x32631664c524cae51cc4cf1c831a3082),(500,p 0x32631664c524ba649cc3cd1883122082),(250,p 0x32631664c5249a641cc3cd1083122082),(167,p 0x32631664b52499e39cc34910830e1882),(333,p 0xc98c58b52899e39cc34910830e1882),(250,p 0x64c62c89e39cc18a50e1882)] ?_
  decide +kernel

theorem step2756 : Forces 13 101 6 [1,0,0,5,0,4,0,0,3,0,2,0] [] Required := by
  refine priced 10000 [(667,p 0x32631664c524ca649cc4472905962882),(666,p 0x32631664c5249a641cc3c62904922082),(4000,p 0x6318)] ?_
  decide +kernel

theorem step2757 : Forces 13 101 6 [1,0,0,0,5,4,0,0,3,0,2,0] [] Required := by
  refine priced 10003 [(690,p 0x32631664c524caa49cc24e51e69a3082),(115,p 0x32631664c5249a641cc1ce51a48e1882),(115,p 0x32631664c52499e39cc1ce51a38e1882),(114,p 0x32631664c52499e39cc1ce51638e1882),(115,p 0xc98c59729492678e730739438e1882),(230,p 0xc98c59729492678e730739438a1082)] ?_
  decide +kernel

theorem step2758 : Forces 13 101 6 [1,0,0,0,0,4,5,0,3,0,2,0] [] Required := by
  refine priced 10003 [(417,p 0x32631664c524992838941899e6922082),(416,p 0x32631664c524992838941879a4922082),(417,p 0x32631664c524992838841879a4922082),(417,p 0x32631664c524992838841879648e1882)] ?_
  decide +kernel

theorem step2759 : Forces 13 101 6 [1,0,0,0,0,4,0,5,3,0,2,0] [] Required := by
  refine priced 73 [(1,p 0x32631664c524629064c3989a279a3082),(1,p 0x32631664c52462905cb39899e69a3082),(3,p 0x32631664c52462904c939889e5962882),(1,p 0x32631664c52462904c939889a5962882),(1,p 0x32631664c52462904c939869a4922082),(6,p 0x64c62c38a1082)] ?_
  decide +kernel

theorem step2760 : Forces 13 101 6 [1,0,0,0,0,4,0,0,3,5,2,0] [] Required := by
  refine priced 18 [(1,p 0x326316318a18c4994c939889e5962882),(1,p 0x326316318a18c4934c839879a4922082),(1,p 0x19318b18c51344739869638e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step6685 : Forces 13 101 7 [1,0,0,0,0,4,0,0,3,0,2,5] [6] Required := by
  refine priced 18 [(1,p 0xc98a4994c939889e5962882),(1,p 0xc98a4934c839879a4922082),(1,p 0x18a51344739869638e1882)] ?_
  decide +kernel

theorem step6686 : Forces 13 101 7 [1,6,0,0,0,4,0,0,3,0,2,5] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step6687 : Forces 13 101 7 [1,0,6,0,0,4,0,0,3,0,2,5] [] Required := by
  refine priced 8 [(1,p 0x64c524ba649cc3cd1883122082),(1,p 0x39ce14a50a1082)] ?_
  decide +kernel

theorem step6688 : Forces 13 101 7 [1,0,0,6,0,4,0,0,3,0,2,5] [] Required := by
  refine priced 10004 [(55,p 0x64c524caa49cc4c72906962882),(361,p 0x64c524ca649cc3c72906962882),(221,p 0x64c524ba649cc3c72905922082),(388,p 0x64c524aa649cc3c72905922082),(222,p 0x64c524aa649cc3c62905922082),(27,p 0x64c52499e39cc3c629038a1082),(817,p 0xa1082)] ?_
  decide +kernel

theorem step6689 : Forces 13 101 7 [1,0,0,0,6,4,0,0,3,0,2,5] [] Required := by
  refine priced 10001 [(667,p 0x64c524ca649cc24e51e6962882),(666,p 0x64c5249a639cc1ce51a48e1882),(667,p 0x38a1082),(333,p 0xa1082)] ?_
  decide +kernel

theorem step6690 : Forces 13 101 7 [1,0,0,0,0,4,6,0,3,0,2,5] [] Required := by
  refine priced 10002 [(556,p 0x64c524992838941879e5922082),(555,p 0x64c524992838941879a4922082),(556,p 0x64c524992838941879a48e1882),(555,p 0x529438a1082)] ?_
  decide +kernel

theorem step6691 : Forces 13 101 7 [1,0,0,0,0,4,0,6,3,0,2,5] [] Required := by
  refine priced 10003 [(526,p 0x64c524629054939899a6962882),(527,p 0x64c52462904c939899a5922082),(1052,p 0x1238a1082)] ?_
  decide +kernel

theorem step6692 : Forces 13 101 7 [1,0,0,0,0,4,0,0,3,6,2,5] [] Required := by
  refine priced 18 [(1,p 0x194c939889e5962882),(1,p 0x134c839879a4922082),(1,p 0x1344739869638e1882)] ?_
  decide +kernel

theorem step2761 : Forces 13 101 6 [1,0,0,0,0,4,0,0,3,0,2,5] [] Required := by
  refine splitGap ?_ step6685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6686⟩, step6687⟩, step6688⟩, step6689⟩, True.intro⟩, step6690⟩, step6691⟩, True.intro⟩, step6692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step893 : Forces 13 101 5 [1,0,0,0,0,4,0,0,3,0,2,0] [] Required := by
  refine splitGap ?_ step2753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2754⟩, step2755⟩, step2756⟩, step2757⟩, True.intro⟩, step2758⟩, step2759⟩, True.intro⟩, step2760⟩, True.intro⟩, step2761⟩
  decide +kernel

theorem step2762 : Forces 13 101 6 [1,0,0,0,0,0,4,0,3,0,2,0] [5] Required := by
  refine priced 18 [(1,p 0x64c62cc98a49925072689e5962882),(1,p 0x64c62cc98a49325072279a4922082),(1,p 0x19318b18a51321071e69638e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step2763 : Forces 13 101 6 [1,5,0,0,0,0,4,0,3,0,2,0] [] Required := by
  refine priced 9999 [(111,p 0x32631664c524c9883934cf34518828c2),(222,p 0x32631664c524b9683934cf34518828c2),(111,p 0x32631664c524b9683934cd2c518828c2),(889,p 0x32631664c52499283913cd24418820c2),(334,p 0xc98c58529418c6),(3777,p 0x6318)] ?_
  decide +kernel

theorem step2764 : Forces 13 101 6 [1,0,5,0,0,0,4,0,3,0,2,0] [] Required := by
  refine priced 10003 [(87,p 0x32631664c524c9883974cf1c831a3082),(281,p 0x32631664c524c9683934cf1c83162882),(22,p 0x32631664c524a9283934cb1483122082),(865,p 0x32631664c52499283913cb1483122082),(87,p 0xc98c5972d49264a0e44f10840e1882),(303,p 0xc98c58d14a50e1882)] ?_
  decide +kernel

theorem step2765 : Forces 13 101 6 [1,0,0,5,0,0,4,0,3,0,2,0] [] Required := by
  refine priced 10000 [(667,p 0x32631664c524c9283934472905962882),(666,p 0x32631664c52499283913c62904922082),(4000,p 0x6318)] ?_
  decide +kernel

theorem step2766 : Forces 13 101 6 [1,0,0,0,5,0,4,0,3,0,2,0] [] Required := by
  refine priced 100 [(5,p 0x32631664c524c96839324c51e7962882),(1,p 0x32631664c524b94839324c51e7962882),(2,p 0x32631664c524992838f1cc51e5962882),(4,p 0x32631664c524992838f1cc51638e1882),(4,p 0x64c62c38a1082),(6,p 0x19318b0a1082)] ?_
  decide +kernel

theorem step2767 : Forces 13 101 6 [1,0,0,0,0,5,4,0,3,0,2,0] [] Required := by
  refine priced 10003 [(417,p 0x32631664c524992838941899e6922082),(416,p 0x32631664c524992838941879a4922082),(417,p 0x32631664c524992838841879a4922082),(417,p 0x32631664c524992838841879648e1882)] ?_
  decide +kernel

theorem step2768 : Forces 13 101 6 [1,0,0,0,0,0,4,5,3,0,2,0] [] Required := by
  refine priced 33 [(1,p 0x32631664c524629029472699e5962882),(1,p 0x19318b32629231482689e5962882),(1,p 0x19318b3262922d482689a5922082),(1,p 0xc98c59931492279a4922082)] ?_
  decide +kernel

theorem step2769 : Forces 13 101 6 [1,0,0,0,0,0,4,0,3,5,2,0] [] Required := by
  refine priced 18 [(1,p 0x326316318a18c49925072689e5962882),(1,p 0x326316318a18c49325072279a4922082),(1,p 0x19318b18c51321071e69638e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step6693 : Forces 13 101 7 [1,0,0,0,0,0,4,0,3,0,2,5] [6] Required := by
  refine priced 18 [(1,p 0xc98a49925072689e5962882),(1,p 0xc98a49325072279a4922082),(1,p 0x18a51321071e69638e1882)] ?_
  decide +kernel

theorem step6694 : Forces 13 101 7 [1,6,0,0,0,0,4,0,3,0,2,5] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step6695 : Forces 13 101 7 [1,0,6,0,0,0,4,0,3,0,2,5] [] Required := by
  refine priced 10002 [(133,p 0x64c524c9683934cf1c83162882),(221,p 0x64c524c9683934cf1883162882),(354,p 0x64c52499283933cb1483122082),(619,p 0x64c52499283913cb1483122082),(45,p 0x64c524992838f3cb10830e1882),(575,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step6696 : Forces 13 101 7 [1,0,0,6,0,0,4,0,3,0,2,5] [] Required := by
  refine priced 10000 [(208,p 0x64c524c9683933c72905962882),(417,p 0x64c524b9283933c72905962882),(625,p 0x64c524a9283933c72905922082),(625,p 0xa1082)] ?_
  decide +kernel

theorem step6697 : Forces 13 101 7 [1,0,0,0,6,0,4,0,3,0,2,5] [] Required := by
  refine priced 16 [(1,p 0x64c524b96839324c51e7962882),(1,p 0x64c524992838f1cc51658e1882),(2,p 0xa1082)] ?_
  decide +kernel

theorem step6698 : Forces 13 101 7 [1,0,0,0,0,6,4,0,3,0,2,5] [] Required := by
  refine priced 10002 [(556,p 0x64c524992838941879e5922082),(555,p 0x64c524992838941879a4922082),(556,p 0x64c524992838941879a48e1882),(555,p 0x529438a1082)] ?_
  decide +kernel

theorem step6699 : Forces 13 101 7 [1,0,0,0,0,0,4,6,3,0,2,5] [] Required := by
  refine priced 10001 [(180,p 0x64c524629031472e99e5962882),(651,p 0x32629231482689e5962882),(180,p 0x32629231482689e5922082),(68,p 0x2659248e1882),(22,p 0x18c61248e1882),(68,p 0x18c61238e1882)] ?_
  decide +kernel

theorem step6700 : Forces 13 101 7 [1,0,0,0,0,0,4,0,3,6,2,5] [] Required := by
  refine priced 18 [(1,p 0x1925072689e5962882),(1,p 0x1325072279a4922082),(1,p 0x1321071e69638e1882)] ?_
  decide +kernel

theorem step2770 : Forces 13 101 6 [1,0,0,0,0,0,4,0,3,0,2,5] [] Required := by
  refine splitGap ?_ step6693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6694⟩, step6695⟩, step6696⟩, step6697⟩, step6698⟩, True.intro⟩, step6699⟩, True.intro⟩, step6700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step894 : Forces 13 101 5 [1,0,0,0,0,0,4,0,3,0,2,0] [] Required := by
  refine splitGap ?_ step2762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2763⟩, step2764⟩, step2765⟩, step2766⟩, step2767⟩, True.intro⟩, step2768⟩, True.intro⟩, step2769⟩, True.intro⟩, step2770⟩
  decide +kernel

theorem step895 : Forces 13 101 5 [1,0,0,0,0,0,0,4,3,0,2,0] [] Required := by
  refine priced 10005 [(39,p 0x64c62cc98a48c520cae99e5962882),(827,p 0x64c62cc98a48c5209a689e5962882),(38,p 0x64c62cc98a48c5209a689a5922082),(138,p 0x64c62cc98a48c5209a689a4922082),(48,p 0x64c62cc98a48c5209a66924922082),(56,p 0x64c62c9a269238e1882),(219,p 0xc98c58631838e1882)] ?_
  decide +kernel

theorem step896 : Forces 13 101 5 [1,0,0,0,0,0,0,0,3,4,2,0] [] Required := by
  refine priced 18 [(1,p 0x64c62c63143189329a689e5962882),(1,p 0x64c62c63143189269a279a4922082),(1,p 0x326316318a2689e69638e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step2771 : Forces 13 101 6 [1,0,0,0,0,0,0,0,3,0,2,4] [5] Required := by
  refine priced 18 [(1,p 0x193149329a689e5962882),(1,p 0x193149269a279a4922082),(1,p 0x314a2689e69638e1882)] ?_
  decide +kernel

theorem step2772 : Forces 13 101 6 [1,5,0,0,0,0,0,0,3,0,2,4] [] Required := by
  refine collision 0 2 10 12 6 ?_
  decide +kernel

theorem step13909 : Forces 13 101 8 [1,0,5,0,0,0,0,0,3,0,2,4] [7] Required := by
  refine priced 18 [(1,p 0xc98a4994d344f1483162882),(1,p 0xc98a4934d13cd1083122082),(1,p 0x62944d13cd14840e1882)] ?_
  decide +kernel

theorem step63997 : Forces 13 101 10 [1,7,5,0,0,0,0,0,3,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca69a278a41852082902),(1,p 0x64c5249a689e68841842082102),(1,p 0xc5289a279a2908)] ?_
  decide +kernel

theorem step63998 : Forces 13 101 10 [1,7,5,9,0,0,0,0,3,0,2,4] [] Required := by
  refine priced 10001 [(385,p 0x3262925d33cf18a40c51852882942),(577,p 0xc98a4974cf3452902946),(384,p 0xc98a4934cf3452902946),(2692,p 0x2279a294a)] ?_
  decide +kernel

theorem step118070 : Forces 13 101 11 [1,7,5,0,9,0,0,0,3,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step118071 : Forces 13 101 11 [1,7,5,10,9,0,0,0,3,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step188215 : Forces 13 101 12 [1,7,5,0,9,10,0,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step188216 : Forces 13 101 12 [1,7,5,11,9,10,0,0,3,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step188217 : Forces 13 101 12 [1,7,5,0,9,10,11,0,3,0,2,4] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c58a41842082102),(3333,p 0x4210)] ?_
  decide +kernel

theorem step188218 : Forces 13 101 12 [1,7,5,0,9,10,0,11,3,0,2,4] [] Required := by
  refine priced 50 [(5,p 0xc98a48c520992730839468c41852082902),(1,p 0x192d491e39cc),(8,p 0x39ce)] ?_
  decide +kernel

theorem step188219 : Forces 13 101 12 [1,7,5,0,9,10,0,0,3,11,2,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step118072 : Forces 13 101 11 [1,7,5,0,9,10,0,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188216⟩, True.intro⟩, True.intro⟩, step188217⟩, step188218⟩, True.intro⟩, step188219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118073 : Forces 13 101 11 [1,7,5,0,9,0,10,0,3,0,2,4] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e3c731458a41842082102),(3333,p 0x8420318c)] ?_
  decide +kernel

theorem step118074 : Forces 13 101 11 [1,7,5,0,9,0,0,10,3,0,2,4] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step118075 : Forces 13 101 11 [1,7,5,0,9,0,0,0,3,10,2,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step63999 : Forces 13 101 10 [1,7,5,0,9,0,0,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step118070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118071⟩, True.intro⟩, step118072⟩, step118073⟩, step118074⟩, True.intro⟩, step118075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118076 : Forces 13 101 11 [1,7,5,0,0,9,0,0,3,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step118077 : Forces 13 101 11 [1,7,5,10,0,9,0,0,3,0,2,4] [] Required := by
  refine priced 10002 [(714,p 0x1931492e992730f18a40c51852882942),(715,p 0x3262924d320e61e3148)] ?_
  decide +kernel

theorem step188220 : Forces 13 101 12 [1,7,5,0,10,9,0,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step188221 : Forces 13 101 12 [1,7,5,11,10,9,0,0,3,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step410162 : Forces 13 101 15 [1,7,5,0,10,9,11,0,3,0,2,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step410163 : Forces 13 101 15 [1,7,5,14,10,9,11,0,3,0,2,4] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step434843 : Forces 13 101 16 [1,7,5,0,10,9,11,14,3,0,2,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434844 : Forces 13 101 16 [1,7,5,15,10,9,11,14,3,0,2,4] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step434845 : Forces 13 101 16 [1,7,5,0,10,9,11,14,3,15,2,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step410164 : Forces 13 101 15 [1,7,5,0,10,9,11,14,3,0,2,4] [] Required := by
  refine splitGap ?_ step434843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434844⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410165 : Forces 13 101 15 [1,7,5,0,10,9,11,0,3,14,2,4] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step361477 : Forces 13 101 14 [1,7,5,0,10,9,11,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step410162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410163⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410164⟩, True.intro⟩, step410165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275985 : Forces 13 101 13 [1,7,5,0,10,9,11,0,3,0,2,4] [] Required := by
  refine advance 0 3 ?_ step361477
  decide +kernel

theorem step188222 : Forces 13 101 12 [1,7,5,0,10,9,11,0,3,0,2,4] [] Required := by
  refine advance 1 3 ?_ step275985
  decide +kernel

theorem step188223 : Forces 13 101 12 [1,7,5,0,10,9,0,11,3,0,2,4] [] Required := by
  refine priced 9999 [(833,p 0xc98a48c520992730739468c41852082902),(278,p 0xc98a48c520990730739458a41842082102),(2500,p 0x39ce)] ?_
  decide +kernel

theorem step188224 : Forces 13 101 12 [1,7,5,0,10,9,0,0,3,11,2,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step118078 : Forces 13 101 11 [1,7,5,0,10,9,0,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188221⟩, True.intro⟩, True.intro⟩, step188222⟩, step188223⟩, True.intro⟩, step188224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188225 : Forces 13 101 12 [1,7,5,0,0,9,10,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step188226 : Forces 13 101 12 [1,7,5,11,0,9,10,0,3,0,2,4] [] Required := by
  refine priced 10000 [(370,p 0xc98a495250712830f18a40c51852882942),(1482,p 0x192d49264a0e3452902946),(741,p 0x9420294a)] ?_
  decide +kernel

theorem step410166 : Forces 13 101 15 [1,7,5,0,11,9,10,0,3,0,2,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step410167 : Forces 13 101 15 [1,7,5,14,11,9,10,0,3,0,2,4] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step434846 : Forces 13 101 16 [1,7,5,0,11,9,10,14,3,0,2,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434847 : Forces 13 101 16 [1,7,5,15,11,9,10,14,3,0,2,4] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step434848 : Forces 13 101 16 [1,7,5,0,11,9,10,14,3,15,2,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step410168 : Forces 13 101 15 [1,7,5,0,11,9,10,14,3,0,2,4] [] Required := by
  refine splitGap ?_ step434846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434847⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410169 : Forces 13 101 15 [1,7,5,0,11,9,10,0,3,14,2,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step361478 : Forces 13 101 14 [1,7,5,0,11,9,10,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step410166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410167⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410168⟩, True.intro⟩, step410169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275986 : Forces 13 101 13 [1,7,5,0,11,9,10,0,3,0,2,4] [] Required := by
  refine advance 0 3 ?_ step361478
  decide +kernel

theorem step188227 : Forces 13 101 12 [1,7,5,0,11,9,10,0,3,0,2,4] [] Required := by
  refine advance 1 3 ?_ step275986
  decide +kernel

theorem step188228 : Forces 13 101 12 [1,7,5,0,0,9,10,11,3,0,2,4] [] Required := by
  refine priced 10002 [(1667,p 0x1931491e58a41842082102),(1666,p 0x294a)] ?_
  decide +kernel

theorem step188229 : Forces 13 101 12 [1,7,5,0,0,9,10,0,3,11,2,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step118079 : Forces 13 101 11 [1,7,5,0,0,9,10,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188226⟩, step188227⟩, True.intro⟩, True.intro⟩, step188228⟩, True.intro⟩, step188229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118080 : Forces 13 101 11 [1,7,5,0,0,9,0,10,3,0,2,4] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step118081 : Forces 13 101 11 [1,7,5,0,0,9,0,0,3,10,2,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step64000 : Forces 13 101 10 [1,7,5,0,0,9,0,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step118076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118077⟩, step118078⟩, True.intro⟩, step118079⟩, step118080⟩, True.intro⟩, step118081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64001 : Forces 13 101 10 [1,7,5,0,0,0,9,0,3,0,2,4] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c89e58a41842082102),(1666,p 0x21081a294a)] ?_
  decide +kernel

theorem step64002 : Forces 13 101 10 [1,7,5,0,0,0,0,9,3,0,2,4] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step64003 : Forces 13 101 10 [1,7,5,0,0,0,0,0,3,9,2,4] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step30205 : Forces 13 101 9 [1,7,5,0,0,0,0,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step63997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step63998⟩, step63999⟩, step64000⟩, step64001⟩, step64002⟩, True.intro⟩, step64003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13910 : Forces 13 101 8 [1,7,5,0,0,0,0,0,3,0,2,4] [] Required := by
  refine advance 0 2 ?_ step30205
  decide +kernel

theorem step13911 : Forces 13 101 8 [1,0,5,7,0,0,0,0,3,0,2,4] [] Required := by
  refine priced 9998 [(169,p 0x64c524ba69a239481ca3162882),(424,p 0x64c524aa699e314818a3122082),(170,p 0x64c5249a699e314818a3122082),(423,p 0x64c5249a689a314814a3122082),(424,p 0x64b5249a679a294814a3122082)] ?_
  decide +kernel

end Pure13L101
