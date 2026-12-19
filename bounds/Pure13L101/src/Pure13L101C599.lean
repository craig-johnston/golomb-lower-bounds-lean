import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2642 : Forces 13 101 6 [1,0,0,0,0,3,0,0,4,0,2,0] [5] Required := by
  refine priced 18 [(1,p 0x64c62cc98a4994c939889e5962882),(1,p 0x64c62cc98a4934c839879a4922082),(1,p 0x19318b18a51344739869638e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step2643 : Forces 13 101 6 [1,5,0,0,0,3,0,0,4,0,2,0] [] Required := by
  refine priced 10000 [(158,p 0x32631664c524cae59cc4cf34618830c2),(340,p 0x32631664c524ca649cc4cd34518828c2),(746,p 0x32631664c5249a641cc3cd24418820c2),(68,p 0x32631664c52499e39cc3c91c318818c2),(23,p 0x19318b2278e730629418c6),(4208,p 0x6318)] ?_
  decide +kernel

theorem step2644 : Forces 13 101 6 [1,0,5,0,0,3,0,0,4,0,2,0] [] Required := by
  refine priced 10001 [(250,p 0x32631664c524cae51cc4cf1c831a3082),(500,p 0x32631664c524ba649cc3cd1883122082),(250,p 0x32631664c5249a641cc3cd1083122082),(167,p 0x32631664b52499e39cc34910830e1882),(333,p 0xc98c58b52899e39cc34910830e1882),(250,p 0x64c62c89e39cc18a50e1882)] ?_
  decide +kernel

theorem step2645 : Forces 13 101 6 [1,0,0,5,0,3,0,0,4,0,2,0] [] Required := by
  refine priced 10000 [(667,p 0x32631664c524ca649cc4472905962882),(666,p 0x32631664c5249a641cc3c62904922082),(4000,p 0x6318)] ?_
  decide +kernel

theorem step2646 : Forces 13 101 6 [1,0,0,0,5,3,0,0,4,0,2,0] [] Required := by
  refine priced 10003 [(690,p 0x32631664c524caa49cc24e51e69a3082),(115,p 0x32631664c5249a641cc1ce51a48e1882),(115,p 0x32631664c52499e39cc1ce51a38e1882),(114,p 0x32631664c52499e39cc1ce51638e1882),(115,p 0xc98c59729492678e730739438e1882),(230,p 0xc98c59729492678e730739438a1082)] ?_
  decide +kernel

theorem step2647 : Forces 13 101 6 [1,0,0,0,0,3,5,0,4,0,2,0] [] Required := by
  refine priced 42 [(1,p 0x32631664c524c98838c418ca679e3882),(4,p 0x32631664c524992838841879a4922082)] ?_
  decide +kernel

theorem step2648 : Forces 13 101 6 [1,0,0,0,0,3,0,5,4,0,2,0] [] Required := by
  refine priced 73 [(1,p 0x32631664c524629064c3989a279a3082),(1,p 0x32631664c52462905cb39899e69a3082),(3,p 0x32631664c52462904c939889e5962882),(1,p 0x32631664c52462904c939889a5962882),(1,p 0x32631664c52462904c939869a4922082),(6,p 0x64c62c38a1082)] ?_
  decide +kernel

theorem step2649 : Forces 13 101 6 [1,0,0,0,0,3,0,0,4,5,2,0] [] Required := by
  refine priced 18 [(1,p 0x326316318a18c4994c939889e5962882),(1,p 0x326316318a18c4934c839879a4922082),(1,p 0x19318b18c51344739869638e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step6570 : Forces 13 101 7 [1,0,0,0,0,3,0,0,4,0,2,5] [6] Required := by
  refine priced 18 [(1,p 0xc98a4994c939889e5962882),(1,p 0xc98a4934c839879a4922082),(1,p 0x18a51344739869638e1882)] ?_
  decide +kernel

theorem step6571 : Forces 13 101 7 [1,6,0,0,0,3,0,0,4,0,2,5] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step29889 : Forces 13 101 9 [1,0,6,0,0,3,0,0,4,0,2,5] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step117404 : Forces 13 101 11 [1,8,6,0,0,3,0,0,4,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step117405 : Forces 13 101 11 [1,8,6,10,0,3,0,0,4,0,2,5] [] Required := by
  refine priced 4998 [(156,p 0x1931492e992730f1ca40c51862883142),(625,p 0x3262924d320e61e3148)] ?_
  decide +kernel

theorem step187238 : Forces 13 101 12 [1,8,6,0,10,3,0,0,4,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step187239 : Forces 13 101 12 [1,8,6,11,10,3,0,0,4,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step187240 : Forces 13 101 12 [1,8,6,0,10,3,11,0,4,0,2,5] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step187241 : Forces 13 101 12 [1,8,6,0,10,3,0,11,4,0,2,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step187242 : Forces 13 101 12 [1,8,6,0,10,3,0,0,4,11,2,5] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step117406 : Forces 13 101 11 [1,8,6,0,10,3,0,0,4,0,2,5] [] Required := by
  refine splitGap ?_ step187238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187239⟩, True.intro⟩, True.intro⟩, step187240⟩, step187241⟩, True.intro⟩, step187242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117407 : Forces 13 101 11 [1,8,6,0,0,3,10,0,4,0,2,5] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e68a41842082102)] ?_
  decide +kernel

theorem step117408 : Forces 13 101 11 [1,8,6,0,0,3,0,10,4,0,2,5] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step117409 : Forces 13 101 11 [1,8,6,0,0,3,0,0,4,10,2,5] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step63563 : Forces 13 101 10 [1,8,6,0,0,3,0,0,4,0,2,5] [] Required := by
  refine splitGap ?_ step117404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step117405⟩, step117406⟩, True.intro⟩, step117407⟩, step117408⟩, True.intro⟩, step117409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29890 : Forces 13 101 9 [1,8,6,0,0,3,0,0,4,0,2,5] [] Required := by
  refine advance 0 2 ?_ step63563
  decide +kernel

theorem step29891 : Forces 13 101 9 [1,0,6,8,0,3,0,0,4,0,2,5] [] Required := by
  refine priced 10001 [(526,p 0x32629255324e61e314818a3122082),(263,p 0x3262924d324e61e314818a3122082),(264,p 0x3262924d320e61e314818a3122082),(263,p 0x3262924d320e61a314818a3122082),(263,p 0x19314926990730d18a4122082),(263,p 0x111ce70a1082)] ?_
  decide +kernel

theorem step29892 : Forces 13 101 9 [1,0,6,0,8,3,0,0,4,0,2,5] [] Required := by
  refine priced 9999 [(769,p 0x32629265324e612728f1883162882),(513,p 0x3262924d11ce60e728b10830e1882),(256,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step29893 : Forces 13 101 9 [1,0,6,0,0,3,8,0,4,0,2,5] [] Required := by
  refine priced 9998 [(192,p 0x32629264b41c520c4cf1c831a3082),(385,p 0x3262925c941c4a0c44d1483122082),(769,p 0x3262924c941c420c3cd1083122082),(577,p 0x14a50a1082)] ?_
  decide +kernel

theorem step29894 : Forces 13 101 9 [1,0,6,0,0,3,0,8,4,0,2,5] [] Required := by
  refine priced 10000 [(238,p 0x32629231482e49cc4cd1883162882),(238,p 0x32629231482649cc44d1883162882),(238,p 0x3262922d482649cc3cd1883122082),(476,p 0x32629229482649cc3cd1483122082),(477,p 0x39ce14a50e1882)] ?_
  decide +kernel

theorem step29895 : Forces 13 101 9 [1,0,6,0,0,3,0,0,4,8,2,5] [] Required := by
  refine priced 18 [(1,p 0xca649cc44f1483162882),(1,p 0x9a641cc3cd1083122082),(1,p 0x2688e730d14840e1882)] ?_
  decide +kernel

theorem step13753 : Forces 13 101 8 [1,0,6,0,0,3,0,0,4,0,2,5] [] Required := by
  refine splitGap ?_ step29889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29890⟩, True.intro⟩, step29891⟩, step29892⟩, True.intro⟩, step29893⟩, step29894⟩, True.intro⟩, step29895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6572 : Forces 13 101 7 [1,0,6,0,0,3,0,0,4,0,2,5] [] Required := by
  refine advance 10 12 ?_ step13753
  decide +kernel

theorem step6573 : Forces 13 101 7 [1,0,0,6,0,3,0,0,4,0,2,5] [] Required := by
  refine priced 10004 [(55,p 0x64c524caa49cc4c72906962882),(361,p 0x64c524ca649cc3c72906962882),(221,p 0x64c524ba649cc3c72905922082),(388,p 0x64c524aa649cc3c72905922082),(222,p 0x64c524aa649cc3c62905922082),(27,p 0x64c52499e39cc3c629038a1082),(817,p 0xa1082)] ?_
  decide +kernel

theorem step6574 : Forces 13 101 7 [1,0,0,0,6,3,0,0,4,0,2,5] [] Required := by
  refine priced 10001 [(667,p 0x64c524ca649cc24e51e6962882),(666,p 0x64c5249a639cc1ce51a48e1882),(667,p 0x38a1082),(333,p 0xa1082)] ?_
  decide +kernel

theorem step6575 : Forces 13 101 7 [1,0,0,0,0,3,6,0,4,0,2,5] [] Required := by
  refine priced 10002 [(556,p 0x64c524992838941879e5922082),(555,p 0x64c524992838941879a4922082),(556,p 0x64c524992838941879a48e1882),(555,p 0x529438a1082)] ?_
  decide +kernel

theorem step6576 : Forces 13 101 7 [1,0,0,0,0,3,0,6,4,0,2,5] [] Required := by
  refine priced 10003 [(526,p 0x64c524629054939899a6962882),(527,p 0x64c52462904c939899a5922082),(1052,p 0x1238a1082)] ?_
  decide +kernel

theorem step6577 : Forces 13 101 7 [1,0,0,0,0,3,0,0,4,6,2,5] [] Required := by
  refine priced 18 [(1,p 0x194c939889e5962882),(1,p 0x134c839879a4922082),(1,p 0x1344739869638e1882)] ?_
  decide +kernel

theorem step2650 : Forces 13 101 6 [1,0,0,0,0,3,0,0,4,0,2,5] [] Required := by
  refine splitGap ?_ step6570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6571⟩, step6572⟩, step6573⟩, step6574⟩, True.intro⟩, step6575⟩, step6576⟩, True.intro⟩, step6577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step865 : Forces 13 101 5 [1,0,0,0,0,3,0,0,4,0,2,0] [] Required := by
  refine splitGap ?_ step2642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2643⟩, step2644⟩, step2645⟩, step2646⟩, True.intro⟩, step2647⟩, step2648⟩, True.intro⟩, step2649⟩, True.intro⟩, step2650⟩
  decide +kernel

theorem step866 : Forces 13 101 5 [1,0,0,0,0,3,0,0,0,4,2,0] [] Required := by
  refine priced 10 [(1,p 0x64c62c63145d544839879a4922082),(1,p 0x64c62c63145d544839879a48e1882)] ?_
  decide +kernel

theorem step2651 : Forces 13 101 6 [1,0,0,0,0,3,0,0,0,0,2,4] [5] Required := by
  refine priced 18 [(1,p 0x196594c939889e5962882),(1,p 0x196534c839879a4922082),(1,p 0x194d344739869638e1882)] ?_
  decide +kernel

theorem step2652 : Forces 13 101 6 [1,5,0,0,0,3,0,0,0,0,2,4] [] Required := by
  refine collision 0 2 10 12 6 ?_
  decide +kernel

end Pure13L101
